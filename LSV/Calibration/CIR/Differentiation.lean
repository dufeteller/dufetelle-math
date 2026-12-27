/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Exponent

/-!
# Differentiating arbitrary linearly growing averages under the unnormalized density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

structure Probe where
  f : ℝ → ℝ → ℝ
  d : ℝ → ℝ → ℝ
  mf : ∀ x, Measurable (f x)
  md : ∀ x, Measurable (d x)
  derivative : ∀ x, ∀ y > 0, HasDerivAt (fun z => f z y) (d x y) x
  bound : ∃ K : ℝ, 0 < K ∧ ∀ x, ∀ y > 0, |f x y| ≤ K*(1+y) ∧ |d x y| ≤ K*(1+y)

def mass (P : Probe) (x : ℝ) := ∫ y, C.raw x y*P.f x y ∂ray
def flow (P : Probe) (x y : ℝ) := C.raw x y*C.slope x y*P.f x y + C.raw x y*P.d x y

theorem mass_integrable (P : Probe) (x : ℝ) :
    Integrable (fun y => C.raw x y*P.f x y) ray := by
  obtain ⟨K,hK,h⟩ := P.bound
  have hi := ((C.var x).inverse_integrable 0).mul_const K
  refine hi.mono' ((C.raw_measurable x).mul (P.mf x)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < C.raw x y := (C.S x).raw_pos _ hy
  rw [norm_mul,Real.norm_of_nonneg hp.le,pow_zero,div_one]
  exact (mul_le_mul_of_nonneg_left (h x y hy).1 hp.le).trans_eq (by unfold raw Ψ; ring)

theorem flow_bound (P : Probe) (x : ℝ) :
    ∃ B : ℝ → ℝ, Integrable B ray ∧ ∀ᶠ z in 𝓝 x, ∀ y > 0, ‖C.flow P z y‖ ≤ B y := by
  obtain ⟨K,hK,h⟩ := P.bound
  obtain ⟨D,hD,hd⟩ := C.bound
  obtain ⟨B,hB,hb⟩ := (C.var x).inverse_envelope 1
  obtain ⟨A,hA,ha⟩ := (C.var x).inverse_envelope 0
  refine ⟨_,(hB.mul_const (2*D*K)).add (hA.mul_const K),?_⟩
  filter_upwards [hb,ha] with z hz hu y hy
  have hp : 0 < C.raw z y := (C.S z).raw_pos _ hy
  have hs := (C.S z).scale_pos hy
  have hb' := hz y hy
  have ha' := hu y hy
  rw [pow_one] at hb'
  rw [pow_zero,div_one] at ha'
  rw [flow,Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg hp.le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (C.slope_bound hd z hy) hp.le)
      (h z y hy).1 (abs_nonneg _) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by unfold raw Ψ; ring))
      (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 2*D*K))
  rw [norm_mul,Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left (h z y hy).2 hp.le).trans
    ((le_of_eq (by unfold raw Ψ; ring)).trans (mul_le_mul_of_nonneg_right ha' hK.le))

theorem differentiate (P : Probe) (x : ℝ) :
    Integrable (C.flow P x) ray ∧ HasDerivAt (C.mass P) (∫ y, C.flow P x y ∂ray) x := by
  obtain ⟨B,hB,h⟩ := C.flow_bound P x
  have hm := C.raw_measurable x
  have hf : Measurable (C.flow P x) := ((hm.mul (C.slope_measurable x)).mul (P.mf x)).add
    (hm.mul (P.md x))
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => C.raw z y*P.f z y) (F' := C.flow P)
    (s := {z | ∀ y > 0, ‖C.flow P z y‖ ≤ B y}) h
    (.of_forall fun z => (C.mass_integrable P z).aestronglyMeasurable)
    (C.mass_integrable P x) hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy _ hz => hz y hy) hB
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy z _ =>
      (C.raw_derivative z hy).mul (P.derivative z y hy))

end Curve

end
end LSV.Calibration.CIR
