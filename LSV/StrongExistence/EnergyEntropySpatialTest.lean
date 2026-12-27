/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyEntropyRegularization
import LSV.StrongExistence.RelativeFluxPairing
import LSV.RectangleFisherL1

/-! The entropy test on smooth periodic spatial approximations of the
energy density and its two currents. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace LSV

/-- Pair a smooth periodic divergence with the regularized logarithm.
The logarithm only needs one derivative and the density may have either
sign in this spatial approximation. -/
theorem energyEntropy_divergence_pair_periodic {Lx Ly ε : ℝ} (hε : 0 < ε)
    (hx : 0 ≤ Lx) (hy : 0 ≤ Ly) (p J K : ℝ × ℝ → ℝ)
    (hp : ContDiff ℝ 1 p) (hJ : ContDiff ℝ 1 J) (hK : ContDiff ℝ 1 K)
    (pp : PeriodicXY p Lx Ly) (pJ : PeriodicXY J Lx Ly) (pK : PeriodicXY K Lx Ly) :
    (∫ z, energyEntropyLog ε (p z)*(partialX J z+partialY K z) ∂rectangleMeasure Lx Ly) =
      -(∫ z, energyEntropyCurvature ε (p z)*(partialX p z*J z+partialY p z*K z)
        ∂rectangleMeasure Lx Ly) := by
  let F := fun z => energyEntropyLog ε (p z)
  let Fx := fun z => energyEntropyCurvature ε (p z)*partialX p z
  let Fy := fun z => energyEntropyCurvature ε (p z)*partialY p z
  have cF : Continuous F := (energyEntropyLog_contDiff hε).continuous.comp hp.continuous
  have cC := (energyEntropyCurvature_continuous hε).comp hp.continuous
  have cFx : Continuous Fx := cC.mul (continuous_partialX_of_contDiff_one _ hp)
  have cFy : Continuous Fy := cC.mul (continuous_partialY_of_contDiff_one _ hp)
  have cJ := continuous_partialX_of_contDiff_one _ hJ
  have cK := continuous_partialY_of_contDiff_one _ hK
  have dFx (x y : ℝ) : HasDerivAt (fun s => F (s,y)) (Fx (x,y)) x := by
    have h := (energyEntropyLog_hasDerivAt hε (p (x,y))).comp x
      (hasDerivAt_partialX_slice_of_contDiff_one _ hp x y)
    exact h
  have dFy (x y : ℝ) : HasDerivAt (fun s => F (x,s)) (Fy (x,y)) y := by
    have h := (energyEntropyLog_hasDerivAt hε (p (x,y))).comp y
      (hasDerivAt_partialY_slice_of_contDiff_one _ hp x y)
    exact h
  have ex := rectangle_ibp_x (fun x y => F (x,y)) (fun x y => Fx (x,y)) (fun x y => J (x,y))
    (fun x y => partialX J (x,y)) Lx Ly hx cF cFx hJ.continuous cJ
    (fun y x => congrArg (energyEntropyLog ε) (pp.1 y x)) pJ.1
    dFx (fun x y => hasDerivAt_partialX_slice_of_contDiff_one _ hJ x y)
  have ey := rectangle_ibp_y (fun x y => F (x,y)) (fun x y => Fy (x,y)) (fun x y => K (x,y))
    (fun x y => partialY K (x,y)) Lx Ly hy cFy cK
    (fun x y => congrArg (energyEntropyLog ε) (pp.2 x y)) pK.2
    dFy (fun x y => hasDerivAt_partialY_slice_of_contDiff_one _ hK x y)
  rw [rectIntegral_eq_product_integral _ _ (fun z => F z*partialX J z) (cF.mul cJ),
    rectIntegral_eq_product_integral _ _ (fun z => Fx z*J z) (cFx.mul hJ.continuous)] at ex
  rw [rectIntegral_eq_product_integral _ _ (fun z => F z*partialY K z) (cF.mul cK),
    rectIntegral_eq_product_integral _ _ (fun z => Fy z*K z) (cFy.mul hK.continuous)] at ey
  have ii (f : ℝ × ℝ → ℝ) (hf : Continuous f) : Integrable f (rectangleMeasure Lx Ly) := by
    rw [rectangleMeasure, Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h₁ : (fun z => energyEntropyLog ε (p z)*(partialX J z+partialY K z)) =
      (fun z => F z*partialX J z)+(fun z => F z*partialY K z) := funext (fun z => mul_add ..)
  have h₂ : (fun z => energyEntropyCurvature ε (p z)*(partialX p z*J z+partialY p z*K z)) =
      (fun z => Fx z*J z)+(fun z => Fy z*K z) := funext (fun z => by dsimp [Fx,Fy]; ring)
  rw [h₁,h₂]
  change (∫ z, F z*partialX J z+F z*partialY K z ∂rectangleMeasure Lx Ly) =
    -(∫ z, Fx z*J z+Fy z*K z ∂rectangleMeasure Lx Ly)
  rw [integral_add
    (ii (fun z => F z*partialX J z) (cF.mul cJ)) (ii (fun z => F z*partialY K z) (cF.mul cK)),
    integral_add (ii (fun z => Fx z*J z) (cFx.mul hJ.continuous))
      (ii (fun z => Fy z*K z) (cFy.mul hK.continuous))]
  unfold rectangleMeasure
  rw [ex,ey,neg_add]

end LSV
