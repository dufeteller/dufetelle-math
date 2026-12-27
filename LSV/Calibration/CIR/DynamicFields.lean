/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.QuadraticConstruction

/-!
# The physical observables and the inverse moment condition (M)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}


abbrev law := U.F.paid
abbrev M := Physical.mean U.h.p
abbrev X := U.energy.row .price
abbrev I := U.energy.row .factor
abbrev J := Score.J (D.data P) U.F.q

def ℒ (z : ℝ × ℝ) := ∫ y, Mode.weighted.w y * U.h.conditional (z,y) ∂ray

def InverseMoment (p K : ℝ) := Budget U.law (fun z => U.ℒ z ^ (-p)) (K*U.N)

theorem ae_fibres : ∀ᵐ z ∂U.law, U.h.Fibre z :=
  U.F.paid_ac.ae_le (U.F.prices_ac.ae_le U.h.fibres)

theorem ℒ_meas : Measurable U.ℒ :=
  ((Mode.weighted.measurable.comp measurable_snd).mul
    U.h.conditional_measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem weight_integrable (hz : U.h.Fibre z) :
    Integrable (fun y => Mode.weighted.w y * U.h.conditional (z,y)) ray ∧
    ∀ᵐ y ∂ray, Mode.weighted.w y * U.h.conditional (z,y) ∈ Icc 0 (U.h.conditional (z,y)) := by
  have hh : ∀ᵐ y ∂ray, Mode.weighted.w y * U.h.conditional (z,y) ∈ Icc 0 (U.h.conditional (z,y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨hl,hu⟩ := Mode.weighted.bounds hy
    exact ⟨mul_nonneg hl.le (hz.nonnegative y),mul_le_of_le_one_left (hz.nonnegative y) hu⟩
  refine ⟨hz.density.mono' (Mode.weighted.measurable.mul
    (U.h.conditional_measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_,hh⟩
  filter_upwards [hh] with y hy
  exact (Real.norm_of_nonneg hy.1).trans_le hy.2

theorem ℒ_bounds (hz : U.h.Fibre z) : U.ℒ z ∈ Ioc 0 1 := by
  obtain ⟨hi,hh⟩ := U.weight_integrable hz
  have hp := hh.mono fun _ hy => hy.1
  refine ⟨(integral_nonneg_of_ae hp).lt_of_ne ?_,(integral_mono_ae hi hz.density
    (hh.mono fun _ hy => hy.2)).trans_eq hz.mass⟩
  intro he
  have hu := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp he.symm
  have hv : (fun y => U.h.conditional (z,y)) =ᵐ[ray] fun _ => 0 := by
    filter_upwards [hu,ae_restrict_mem measurableSet_Ioi] with y hy hy'
    exact (mul_eq_zero.mp hy).resolve_left (Mode.weighted.bounds hy').1.ne'
  exact zero_ne_one ((MeasureTheory.integral_zero ℝ ℝ (μ := ray)).symm.trans ((integral_congr_ae hv.symm).trans hz.mass))

theorem ℒ_eq (hz : U.h.Fibre z) :
    U.ℒ z / U.M z = ∫ y, U.h.root .price (z,y)^2/(1+y) ∂ray := by
  rw [ℒ,← integral_div]
  apply integral_congr_ae
  filter_upwards [hz.horizontal] with y hy
  rw [hy]
  unfold M Mode.w
  ring

theorem energy_budget : Budget U.law U.X U.N ∧ Budget U.law U.I U.N := by
  have hx : Integrable U.X U.law := (U.energy.row_integral .price).1
  have hy : Integrable U.I U.law := (U.energy.row_integral .factor).1
  have hn : U.N = 1 + ((∫ z, U.X z ∂U.law) + ∫ z, U.I z ∂U.law) :=
    congrArg (1 + ·) (integral_add hx hy)
  have h₁ : 0 ≤ ∫ z, U.X z ∂U.law := integral_nonneg (U.energy.row_positive .price)
  have h₂ : 0 ≤ ∫ z, U.I z ∂U.law := integral_nonneg (U.energy.row_positive .factor)
  exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
