/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalCIR
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Reciprocal coordinate as a measure preserving map with its Jacobian
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.Calibration.V5
noncomputable section


open LSV.Interval (Point Cylinder)
open scoped ContDiff
namespace CIRLoading
namespace Change

variable {g : ℝ} {κ : Measure ℝ} [SFinite κ]

def jac (g y : ℝ) := g^2/y^2

theorem nonneg (g y : ℝ) : 0 ≤ jac g y := by unfold jac;positivity

theorem inv_all (hg : 0 < g) : Function.Involutive (reciprocal g) := by
  intro y
  by_cases hy : y = 0
  · simp [reciprocal,hy]
  unfold reciprocal
  field_simp

def line (hg : 0 < g) : ℝ ≃ᵐ ℝ where
  toFun := reciprocal g
  invFun := reciprocal g
  left_inv := inv_all hg
  right_inv := inv_all hg
  measurable_toFun := measurable_const.div measurable_id
  measurable_invFun := measurable_const.div measurable_id

def plane (hg : 0 < g) := (MeasurableEquiv.refl ℝ).prodCongr (line hg)

def space (hg : 0 < g) := (MeasurableEquiv.refl ℝ).prodCongr (plane hg)

theorem mj (g : ℝ) : Measurable (jac g) := by unfold jac;fun_prop

theorem scalar (hg : 0 < g) :
    MeasurePreserving (line hg)
      (volume.withDensity (fun y => ENNReal.ofReal (jac g y))) volume := by
  let E := ({0} : Set ℝ)ᶜ
  have he : MeasurableSet E := (measurableSet_singleton _).compl
  have hm : (volume : Measure ℝ).restrict E = volume :=
    Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff,E])
  have hi : reciprocal g '' E = E := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact div_ne_zero (pow_ne_zero _ hg.ne') (show y ≠ 0 from hy)
    exact fun hx => ⟨reciprocal g x,div_ne_zero (pow_ne_zero _ hg.ne')
      (show x ≠ 0 from hx),inv_all hg x⟩
  have hd (x) (hx : x ∈ E) : HasDerivWithinAt (reciprocal g) (-jac g x) E x := by
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_const x (g^2)).div (hasDerivAt_id' x) (show x ≠ 0 from hx) using 1
    · rfl
    simp [jac,neg_div]
  refine ⟨(line hg).measurable,?_⟩
  ext1 s hs
  rw [Measure.map_apply (line hg).measurable hs,withDensity_apply _ ((line hg).measurable hs)]
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul he hd (inv_all hg).injective.injOn
    (s.indicator (fun _ => (1:ℝ≥0∞)))
  rw [hi,hm,lintegral_indicator hs,lintegral_one,Measure.restrict_apply_univ] at hh
  rw [← lintegral_indicator ((line hg).measurable hs),hh]
  apply lintegral_congr
  intro y
  by_cases hy : reciprocal g y ∈ s
  · rw [indicator_of_mem (show y ∈ line hg ⁻¹' s from hy),indicator_of_mem hy,mul_one,
      abs_neg,abs_of_nonneg (nonneg g y)]
  rw [indicator_of_notMem (show y ∉ line hg ⁻¹' s from hy),indicator_of_notMem hy,mul_zero]

theorem planar (hg : 0 < g) : MeasurePreserving (plane hg)
    (volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (jac g z.2))) volume := by
  rw [Measure.volume_eq_prod,← prod_withDensity_right (mj g).ennreal_ofReal]
  exact (MeasurePreserving.id volume).prod (scalar hg)

theorem spacetime (hg : 0 < g) : MeasurePreserving (space hg)
    ((κ.prod volume).withDensity (fun z : Point => ENNReal.ofReal (jac g z.2.2))) (κ.prod volume) := by
  rw [← prod_withDensity_right (show Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (jac g z.2))
    from ((mj g).comp measurable_snd).ennreal_ofReal)]
  exact (MeasurePreserving.id κ).prod (planar hg)

end Change
end CIRLoading

end
end LSV.Calibration.V5
