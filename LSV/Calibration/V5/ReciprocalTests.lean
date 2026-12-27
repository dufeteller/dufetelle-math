/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalWeight

/-!
# Smooth test pullback and the two directional derivative formulas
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

namespace Weight

variable {w : ℝ → ℝ} (h : Weight w) (hg : 0 < g)

theorem local_zero (φ : smoothCompactTests) (z : ℝ × ℝ) (hz : z.2 = 0)
    (hw : Weight w) :
    (fun p : ℝ × ℝ => w p.2 * φ (plane hg p)) =ᶠ[𝓝 z] fun _ => 0 := by
  have he : w =ᶠ[𝓝 z.2] 0 := hz.symm ▸ notMem_tsupport_iff_eventuallyEq.mp hw.avoids
  filter_upwards [continuous_snd.continuousAt.eventually he] with p hp
  simp [show w p.2 = 0 from hp]

def test (h : Weight w) (hg : 0 < g) (φ : smoothCompactTests) : smoothCompactTests := by
  refine ⟨fun z => w z.2 * φ (plane hg z),contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z.2 = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (local_zero hg φ z hz h)
    have hc : ContDiffAt ℝ ∞ (plane hg) z :=
      contDiffAt_fst.prodMk (contDiffAt_const.div contDiffAt_snd hz)
    exact (h.smooth.contDiffAt.comp z contDiffAt_snd).mul (φ.property.1.contDiffAt.comp z hc)
  apply HasCompactSupport.intro ((φ.property.2.image continuous_fst).prod h.compact)
  intro z hz
  by_cases hw : z.2 ∈ tsupport w
  · have hh : plane hg z ∉ tsupport (φ : (ℝ × ℝ) → ℝ) :=
      fun he => hz ⟨⟨plane hg z,he,rfl⟩,hw⟩
    rw [image_eq_zero_of_notMem_tsupport hh,mul_zero]
  rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]

theorem test_apply (φ : smoothCompactTests) (z : ℝ × ℝ) :
    h.test hg φ z = w z.2 * φ (plane hg z) := rfl

theorem derivative_apply (v : ℝ × ℝ) (φ : smoothCompactTests) (z : ℝ × ℝ) :
    smoothTestDerivative v (h.test hg φ) z =
    w z.2 * smoothTestDerivative (v.1,-jac g z.2*v.2) φ (plane hg z) +
      φ (plane hg z)*(deriv w z.2*v.2) := by
  change fderiv ℝ (fun p : ℝ × ℝ => w p.2 * φ (plane hg p)) z v = _
  by_cases hz : z.2 = 0
  · rw [(local_zero hg φ z hz h).fderiv_eq, fderiv_const_apply, hz,
      image_eq_zero_of_notMem_tsupport h.avoids,image_eq_zero_of_notMem_tsupport h.derivative.avoids]
    simp
  have hd : HasDerivAt (reciprocal g) (-jac g z.2) z.2 := by
    convert (hasDerivAt_const z.2 (g^2)).div (hasDerivAt_id' z.2) hz using 1
    · rfl
    simp [jac,neg_div]
  have hc := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (hd.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
  have ha := (h.smooth.differentiable (by simp) z.2).hasDerivAt.comp_hasFDerivAt z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have he := (φ.property.1.differentiable (by simp) (plane hg z)).hasFDerivAt.comp z hc
  change fderiv ℝ ((w ∘ Prod.snd) * ((φ : (ℝ × ℝ) → ℝ) ∘ (plane hg))) z v = _
  erw [(ha.mul he).fderiv]
  rfl

theorem dx (φ : smoothCompactTests) (z : ℝ × ℝ) :
    smoothTestDerivative (1,0) (h.test hg φ) z =
    w z.2*smoothTestDerivative (1,0) φ (plane hg z) := by
  rw [h.derivative_apply]
  simp

theorem dy (φ : smoothCompactTests) (z : ℝ × ℝ) :
    smoothTestDerivative (0,1) (h.test hg φ) z =
    deriv w z.2 * φ (plane hg z) -
    w z.2*jac g z.2*smoothTestDerivative (0,1) φ (plane hg z) := by
  have he : (0,-jac g z.2) = (-jac g z.2) • ((0,1) : ℝ × ℝ) := by
    simp [Prod.smul_mk]
  rw [h.derivative_apply]
  simp only [mul_one,he,smoothTestDerivative,LinearMap.coe_mk,AddHom.coe_mk,map_smul,smul_eq_mul]
  ring

end Weight

end Change
end CIRLoading

end
end LSV.Calibration.V5
