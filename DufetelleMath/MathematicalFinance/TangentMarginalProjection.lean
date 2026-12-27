/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.RelativeCalibrationFlux
import LSV.StrongExistence.ClassicalConditionalMoment

open MeasureTheory Set
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

/-- The diagonal tangent flux of the calibrated generator on one spatial period. -/
noncomputable def tangentPriceFlux (Ly : ℝ) (p v r : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  a z.1 * RelativeFlux.fluxVariation (volume.restrict (Icc 0 Ly))
    (fun y => p (z.1, y)) (fun y => v (z.1, y) * p (z.1, y))
    (fun y => r (z.1, y)) (fun y => v (z.1, y) * r (z.1, y)) z.2

/-- The marginal of the linearized diagonal flux is the prescribed coefficient
times the marginal of the perturbation. -/
theorem tangentPriceFlux_marginal (Ly : ℝ) (p v r : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    (hvp : ∀ x, IntegrableOn (fun y => v (x,y) * p (x,y)) (Icc 0 Ly))
    (hvr : ∀ x, IntegrableOn (fun y => v (x,y) * r (x,y)) (Icc 0 Ly))
    (hp : ∀ x, LSV.marginal Ly p x ≠ 0)
    (hvp₀ : ∀ x, LSV.marginal Ly (fun z => v z * p z) x ≠ 0) :
    LSV.marginal Ly (tangentPriceFlux Ly p v r a) = fun x => a x * LSV.marginal Ly r x := by
  funext x
  change (∫ y in Icc 0 Ly, a x * RelativeFlux.fluxVariation (volume.restrict (Icc 0 Ly))
    (fun z => p (x,z)) (fun z => v (x,z) * p (x,z))
    (fun z => r (x,z)) (fun z => v (x,z) * r (x,z)) y) = _
  rw [integral_const_mul, RelativeFlux.integral_fluxVariation _ _ _ _ _ (hvp x) (hvr x) (hp x) (hvp₀ x)]
  rfl

open LSV

/-- The generator built from the tangent diagonal flux, a periodic mixed flux,
and a periodic factor current has the closed scalar forward generator. -/
theorem tangentSpatialGenerator_marginal (Ly : ℝ) (hLy : 0 ≤ Ly)
    (p v r C Y : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    (hp : ∀ x, marginal Ly p x ≠ 0) (hvp : ∀ x, marginal Ly (fun z => v z * p z) x ≠ 0)
    (cp : ContDiff ℝ 2 p) (cv : ContDiff ℝ 2 v) (cr : ContDiff ℝ 2 r) (ca : ContDiff ℝ 2 a)
    (cC : ContDiff ℝ 2 C) (cY : ContDiff ℝ 1 Y)
    (pC : ∀ x, Function.Periodic (fun y => C (x,y)) Ly)
    (pY : ∀ x, Function.Periodic (fun y => Y (x,y)) Ly) :
    let F := tangentPriceFlux Ly p v r a
    let W := fun x => a x * marginal Ly r x
    marginal Ly (fun z => (partialX (partialX F) z + partialX F z) / 2 +
      partialX (partialY C) z + partialY Y z) =
        fun x => (deriv (deriv W) x + deriv W x) / 2 := by
  intro F W
  let q := marginal Ly p
  let A := marginal Ly (fun z => v z * p z)
  let r₀ := marginal Ly r
  let r₁ := marginal Ly (fun z => v z * r z)
  have cq := marginal_contDiff_two Ly p cp
  have cA := marginal_contDiff_two Ly _ (cv.mul cp)
  have cr₀ := marginal_contDiff_two Ly r cr
  have cr₁ := marginal_contDiff_two Ly _ (cv.mul cr)
  have cM : ContDiff ℝ 2 (fun x => q x / A x) := cq.div cA hvp
  have cD : ContDiff ℝ 2 (fun x => r₁ x / A x - r₀ x / q x) :=
    (cr₁.div cA hvp).sub (cr₀.div cq hp)
  have cF : ContDiff ℝ 2 F := by
    change ContDiff ℝ 2 (fun z : ℝ × ℝ => a z.1 *
      ((q z.1 / A z.1) * (v z * r z) -
        ((q z.1 / A z.1) * (v z * p z)) * (r₁ z.1 / A z.1 - r₀ z.1 / q z.1)))
    exact (ca.comp contDiff_fst).mul (((cM.comp contDiff_fst).mul (cv.mul cr)).sub
      (((cM.comp contDiff_fst).mul (cv.mul cp)).mul (cD.comp contDiff_fst)))
  have hW : marginal Ly F = W :=
    tangentPriceFlux_marginal Ly p v r a
      (fun x => (((cv.mul cp).continuous).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)
      (fun x => (((cv.mul cr).continuous).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc) hp hvp
  have cF₁ : ContDiff ℝ 1 F := cF.of_le (by norm_num)
  have cFx : ContDiff ℝ 1 (partialX F) := spatialDirectionalPartial_contDiff_one (1,0) F cF
  have cCy : ContDiff ℝ 1 (partialY C) := spatialDirectionalPartial_contDiff_one (0,1) C cC
  have hWx : marginal Ly (partialX F) = deriv W := by
    funext x
    rw [← hW]
    exact (marginal_derivative_of_contDiff_one Ly F cF₁ x).deriv.symm
  have hWxx : marginal Ly (partialX (partialX F)) = deriv (deriv W) := by
    funext x
    rw [← hWx]
    exact (marginal_derivative_of_contDiff_one Ly (partialX F) cFx x).deriv.symm
  funext x
  have ci : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have i₁ : IntegrableOn (fun y => partialX (partialX F) (x,y)) (Icc 0 Ly) :=
    ((continuous_partialX_of_contDiff_one _ cFx).comp ci).integrableOn_Icc
  have i₂ : IntegrableOn (fun y => partialX F (x,y)) (Icc 0 Ly) :=
    ((continuous_partialX_of_contDiff_one _ cF₁).comp ci).integrableOn_Icc
  have i₃ : IntegrableOn (fun y => partialX (partialY C) (x,y)) (Icc 0 Ly) :=
    ((continuous_partialX_of_contDiff_one _ cCy).comp ci).integrableOn_Icc
  have i₄ : IntegrableOn (fun y => partialY Y (x,y)) (Icc 0 Ly) :=
    ((continuous_partialY_of_contDiff_one _ cY).comp ci).integrableOn_Icc
  change (∫ y in Icc 0 Ly, (partialX (partialX F) (x,y) + partialX F (x,y)) / 2 +
    partialX (partialY C) (x,y) + partialY Y (x,y)) = _
  rw [integral_add (((i₁.fun_add i₂).div_const 2).fun_add i₃) i₄,
    integral_add ((i₁.fun_add i₂).div_const 2) i₃, integral_div, integral_add i₁ i₂]
  change ((marginal Ly (partialX (partialX F)) x + marginal Ly (partialX F) x) / 2 +
    marginal Ly (partialX (partialY C)) x) + marginal Ly (partialY Y) x = _
  rw [hWxx, hWx, marginal_partialX_partialY_zero Ly hLy C cC pC, marginal_partialY_zero Ly hLy Y cY pY]
  simp

end DufetelleMath.MathematicalFinance
