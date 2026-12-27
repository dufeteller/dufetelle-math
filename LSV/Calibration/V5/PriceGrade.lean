/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Spatial
import LSV.Calibration.V5.GoodSections
import LSV.Interval.PriceProjection

/-!
# Uniform envelopes for the weak price derivative

An exceptional price set followed by an exceptional factor set suffices.
We integrate against the fixed Gibbs law at zero parameter.
-/

open MeasureTheory Set Real Filter
open LSV.Interval (testDx testDx_spec PriceBound)
open scoped ContDiff
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


variable {t : ℝ} {j k : ℕ} {f g : ℝ × ℝ → ℝ}

structure PriceGrade (P : Potential d) (t : ℝ) (j : ℕ) (f : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable f
  majorant : ∃ K : ℝ → ℝ, Grade P t j K ∧
    ∀ᵐ x ∂volume, ∀ᵐ y ∂volume.restrict d.I, |f (x,y)| ≤ K y

namespace PriceGrade

theorem bound {A : Stage P ι} (h : PriceGrade P A.t j f)
    (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L) (hj : j ≤ 4) :
    PriceBound (A.law (A.input 0 0)) f := by
  obtain ⟨K,hK,k⟩ := h.majorant
  exact ⟨h.meas,K,A.integrable_grade hL (z := A.input 0 0) hK hj,
    k.mono fun _ hx => (A.law_ac _).ae_le hx⟩

theorem mono (hf : PriceGrade P t j f) (ht : t ∈ Icc 0 d.T) (hj : j ≤ k) :
    PriceGrade P t k f := by
  obtain ⟨K,hK,k⟩ := hf.majorant
  exact ⟨hf.meas,K,hK.mono ht hj,k⟩

theorem add (hf : PriceGrade P t j f) (hg : PriceGrade P t j g) :
    PriceGrade P t j (fun w => f w + g w) := by
  obtain ⟨K,hK,k⟩ := hf.majorant
  obtain ⟨C,hC,c⟩ := hg.majorant
  refine ⟨hf.meas.add hg.meas,_,hK.add hC,?_⟩
  filter_upwards [k,c] with x hx hx'
  filter_upwards [hx,hx'] with y hy hy'
  exact (abs_add_le _ _).trans (add_le_add hy hy')

theorem mul (hf : PriceGrade P t j f) (hg : PriceGrade P t k g) :
    PriceGrade P t (j+k) (fun w => f w * g w) := by
  obtain ⟨K,hK,k'⟩ := hf.majorant
  obtain ⟨C,hC,c⟩ := hg.majorant
  refine ⟨hf.meas.mul hg.meas,_,hK.mul hC,?_⟩
  filter_upwards [k',c] with x hx hx'
  filter_upwards [hx,hx'] with y hy hy'
  rw [abs_mul]
  exact mul_le_mul hy hy' (abs_nonneg _) ((abs_nonneg _).trans hy)

theorem test (P : Potential d) (t : ℝ) (φ : smoothCompactTests) :
    PriceGrade P t 0 φ.val :=
  ⟨φ.property.1.continuous.measurable,_,Grade.const ‖boundedTest φ‖,
    ae_of_all _ fun _ => ae_of_all _ fun _ => (boundedTest φ).norm_coe_le_norm _⟩

theorem exp_test (P : Potential d) (t : ℝ) (φ : smoothCompactTests) :
    PriceGrade P t 0 (fun w => exp (φ w)) := by
  refine ⟨φ.property.1.continuous.measurable.exp,_,Grade.const (exp ‖boundedTest φ‖),
    ae_of_all _ fun x => ae_of_all _ fun y => ?_⟩
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans ((boundedTest φ).norm_coe_le_norm _))

theorem variance (B : Bounds P D) (ht : t ∈ Icc 0 d.T) :
    PriceGrade P t 1 (fun w => d.normalized (t,w)) := by
  obtain ⟨K,_,k⟩ := B.variance_growth.1.bound
  refine ⟨d.measurable_normalized.comp (measurable_const.prodMk measurable_id),_,
    (Grade.fields P ht).1.const_mul K,ae_of_all _ fun x => ?_⟩
  filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
  exact k (t,x,y) ⟨ht,hy⟩

theorem log_slope {B : Bounds P D} (ht : t ∈ Icc 0 d.T)
    (h : ∀ᵐ x ∂volume, B.Good t x) :
    PriceGrade P t 1 (fun w => D.l (t,w)) := by
  refine ⟨D.ml.comp (measurable_const.prodMk measurable_id),_,
    ((Grade.const 1).mono ht (Nat.zero_le 1)).add
      ((Grade.fields P ht).1.const_mul (2*B.C)),?_⟩
  filter_upwards [h] with x hx
  filter_upwards [hx.2.2] with y hy
  apply abs_le.mpr
  constructor <;> linarith only [hy,sq_nonneg (D.l (t,x,y) - 1),sq_nonneg (D.l (t,x,y) + 1),
    sq_nonneg (D.drift (t,x,y)),sq_nonneg (D.mixed (t,x,y)),sq_nonneg (D.l (t,x,y))]

end PriceGrade

def Bounds.PriceTime (B : Bounds P D) (t : ℝ) :=
  (∀ᵐ x ∂volume, B.Good t x) ∧
  ∀ᵐ y ∂volume.restrict d.I, SectionDerivative univ
    (fun x => log (d.normalized (t,x,y))) (fun x => D.l (t,x,y))

theorem Bounds.price_times (B : Bounds P D) :
    ∀ᵐ t ∂volume.restrict (Icc 0 d.T), B.PriceTime t := B.good_sections.and D.logV

end
end LSV.Calibration.V5
