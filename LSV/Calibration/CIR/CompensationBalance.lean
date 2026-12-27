/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationCompact

/-!
# Scalar balances before space and time localization
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

open Tensor (Regular)
variable {η ψ u : ℝ → ℝ} {a b : ℝ}


def row (F H V : Site → ℝ) (u : ℝ → ℝ) (z : Site) :=
  F z*u z.2 + H z*deriv u z.2 + V z*deriv (deriv u) z.2

structure Equation (T : ℝ) where
  U : Site → ℝ
  V : Site → ℝ
  F : Site → ℝ
  H : Site → ℝ
  mU : Measurable U
  mV : Measurable V
  mF : Measurable F
  mH : Measurable H
  iU : Integrable U (Fisher.plane T)
  iV : Integrable V (Fisher.plane T)
  iF : Integrable F (Fisher.plane T)
  iH : Integrable H (Fisher.plane T)
  trace : (ℝ → ℝ) → ℝ → ℝ
  section_eq : ∀ u, Regular u → ∀ᵐ t ∂times T,
    (∫ y, U (t,y)*u y) = trace u t
  balance : ∀ u, Regular u → ∀ t ∈ Icc 0 T,
    trace u t - trace u 0 = ∫ z in past t, row F H V u z ∂Fisher.plane T

theorem time_test {g : Site → ℝ} (hi : Integrable g (Fisher.plane T)) (ht : t ≤ T) :
    (∫ z in past t, g z ∂Fisher.plane T) = ∫ s in Ioc 0 t, ∫ y, g (s,y) := by
  have hm : MeasurableSet (past t) := measurable_fst measurableSet_Iic
  rw [← integral_indicator hm,Fisher.plane,integral_prod _ (hi.indicator hm)]
  have he (s : ℝ) : (∫ y, (past t).indicator g (s,y)) =
      (Iic t).indicator (fun s => ∫ y, g (s,y)) s := by
    by_cases h : s ≤ t <;> simp [indicator,past,h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Iic,Fisher.times,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,min_eq_right ht]

theorem test_int {g : Site → ℝ} (hi : Integrable g (Fisher.plane T)) (hu : Regular u) :
    Integrable (fun z => g z*u z.2) (Fisher.plane T) := by
  obtain ⟨A,hA⟩ := hu.bound
  exact hi.mul_bdd (hu.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => hA z.2)

namespace Equation
variable (E : Equation T)

abbrev rate (u : ℝ → ℝ) := row E.F E.H E.V u

theorem rate_int (hu : Regular u) : Integrable (E.rate u) (Fisher.plane T) :=
  ((test_int E.iF hu).fun_add (test_int E.iH hu.slope)).fun_add (test_int E.iV hu.slope.slope)

theorem weighted (hT : 0 < T) (hu : Regular u) (hη : Regular η) (ht : t ∈ Icc 0 T) :
    η t*E.trace u t - η 0*E.trace u 0 =
      ∫ z in past t, deriv η z.1*(E.U z*u z.2) + η z.1*E.rate u z ∂Fisher.plane T := by
  let G (s : ℝ) := ∫ y, E.rate u (s,y)
  have he (s) (hs : s ∈ Icc 0 T) : E.trace u s-E.trace u 0 = ∫ r in Ioc 0 s, G r :=
    (E.balance u hu s hs).trans (time_test (E.rate_int hu) hs.2)
  have hg : IntegrableOn G (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (E.rate_int hu).integral_prod_left
  obtain ⟨A,hA⟩ := hη.slope.bound
  obtain ⟨B,hB⟩ := hη.bound
  have h₀ := (test_int E.iU hu).bdd_mul
    (hη.slope.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun z => hA z.1)
  have h₁ := (E.rate_int hu).bdd_mul
    (hη.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun z => hB z.1)
  simp only [Function.comp_apply] at h₀ h₁
  rw [time_test (h₀.fun_add h₁) ht.2]
  refine (LSV.Interval.weighted_integral_balance (u := η) (v := deriv η) hT hg he
    (fun s _ => (hη.1.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt)
    hη.slope.1.continuous.continuousOn ht).trans ?_
  refine integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2)
    (le_refl volume)) ?_)
  filter_upwards [E.section_eq u hu,h₀.prod_right_ae,h₁.prod_right_ae] with s hs h₀ h₁
  rw [integral_add h₀ h₁,integral_const_mul,integral_const_mul,hs]

end Equation

end Compensation

end
end LSV.Calibration.CIR
