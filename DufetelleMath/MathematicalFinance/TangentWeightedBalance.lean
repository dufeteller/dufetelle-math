/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentTimeEnergy
import LSV.StrongExistence.EnergyNegativeSobolev

/-! The weighted energy identity for smooth periodic divergence equations. -/

open MeasureTheory Set LSV
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

/-- A divergence on the periodic rectangle pairs against the actual gradient
of a smooth periodic test, in the physical Lebesgue measure. -/
theorem tangent_divergence_pairing (Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (v X Y : ℝ × ℝ → ℝ) (cv : ContDiff ℝ ∞ v) (cX : ContDiff ℝ ∞ X)
    (cY : ContDiff ℝ ∞ Y) (pv : PeriodicXY v Lx Ly) (pX : PeriodicXY X Lx Ly)
    (pY : PeriodicXY Y Lx Ly) :
    (∫ z, v z * (partialX X z + partialY Y z) ∂rectangleMeasure Lx Ly) =
      -(∫ z, partialX v z * X z ∂rectangleMeasure Lx Ly) -
        ∫ z, partialY v z * Y z ∂rectangleMeasure Lx Ly := by
  let F := fun z => v z * partialX X z
  let G := fun z => v z * partialY Y z
  have cF : Continuous F := cv.continuous.mul (smooth_partialX X cX).continuous
  have cG : Continuous G := cv.continuous.mul (smooth_partialY Y cY).continuous
  have iF : Integrable F (rectangleMeasure Lx Ly) :=
    continuous_rect_integrable Lx Ly (fun x y => F (x,y)) cF
  have iG : Integrable G (rectangleMeasure Lx Ly) :=
    continuous_rect_integrable Lx Ly (fun x y => G (x,y)) cG
  have x := smooth_rect_ibp_x Lx Ly hx v X cv cX pv pX
  have y := smooth_rect_ibp_y Lx Ly hy v Y cv cY pv pY
  rw [rectIntegral_eq_product_integral Lx Ly F cF,
    rectIntegral_eq_product_integral Lx Ly (fun z => partialX v z * X z) ((smooth_partialX v cv).continuous.mul cX.continuous)] at x
  rw [rectIntegral_eq_product_integral Lx Ly G cG,
    rectIntegral_eq_product_integral Lx Ly (fun z => partialY v z * Y z) ((smooth_partialY v cv).continuous.mul cY.continuous)] at y
  simp_rw [mul_add]
  rw [integral_add iF iG]
  change (∫ z, F z ∂rectangleMeasure Lx Ly) + (∫ z, G z ∂rectangleMeasure Lx Ly) = _
  unfold rectangleMeasure
  rw [x, y, sub_eq_add_neg]

/-- At each smooth time slice, the equation tested by the weighted perturbation
gives the exact derivative of the physical energy. The source is paired in the
periodic Sobolev dual and both current terms have the divergence sign. -/
theorem hasDerivAt_tangent_weighted_balance (Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (u g du dg : ℝ × (ℝ × ℝ) → ℝ) (X Y : ℝ × ℝ → ℝ) {l r t : ℝ}
    (hl : l < t) (hr : t < r)
    (cu : ContinuousOn u (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (cg : ContinuousOn g (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (cdu : ContinuousOn du (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (cdg : ContinuousOn dg (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hu : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      HasDerivAt (fun v => u (v,z)) (du (s,z)) s)
    (hg : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      HasDerivAt (fun v => g (v,z)) (dg (s,z)) s)
    (sg : ContDiff ℝ ∞ (fun z => g (t,z))) (su : ContDiff ℝ ∞ (fun z => u (t,z)))
    (pg : PeriodicXY (fun z => g (t,z)) Lx Ly) (pu : PeriodicXY (fun z => u (t,z)) Lx Ly)
    (sX : ContDiff ℝ ∞ X) (sY : ContDiff ℝ ∞ Y)
    (pX : PeriodicXY X Lx Ly) (pY : PeriodicXY Y Lx Ly)
    (f : periodicSobolevHminusOne Lx Ly)
    (hsource : ∀ (v : ℝ × ℝ → ℝ) (sv : ContDiff ℝ ∞ v) (pv : PeriodicXY v Lx Ly),
      f (smoothPeriodicSobolevTest v sv pv) =
        ∫ z, v z * (du (t,z) - (partialX X z + partialY Y z)) ∂rectangleMeasure Lx Ly) :
    HasDerivAt (fun s => ∫ z, g (s,z) * (u (s,z))^2 ∂rectangleMeasure Lx Ly)
      (2 * f (smoothPeriodicSobolevTest (fun z => g (t,z) * u (t,z)) (sg.mul su) (pg.mul pu)) -
        2 * ((∫ z, partialX (fun w => g (t,w) * u (t,w)) z * X z ∂rectangleMeasure Lx Ly) +
          ∫ z, partialY (fun w => g (t,w) * u (t,w)) z * Y z ∂rectangleMeasure Lx Ly) +
        ∫ z, dg (t,z) * (u (t,z))^2 ∂rectangleMeasure Lx Ly) t := by
  let R := Icc (0 : ℝ) Lx ×ˢ Icc (0 : ℝ) Ly
  let ν := rectangleMeasure Lx Ly
  let v := fun z => g (t,z) * u (t,z)
  have hc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hν : ν = (volume : Measure (ℝ × ℝ)).restrict R := by
    simp only [ν, R, rectangleMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict R) := by
    rw [← hν]
    dsimp [ν]
    infer_instance
  have htd := hasDerivAt_weighted_tangent_energy (volume : Measure (ℝ × ℝ)) hc hm
    u g du dg hl hr cu cg cdu cdg hu hg
  rw [← hν] at htd
  have ht : t ∈ Icc l r := ⟨hl.le, hr.le⟩
  have cslice {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContinuousOn F (Icc l r ×ˢ R)) :
      ContinuousOn (fun z => F (t,z)) R :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨ht, hz⟩)
  have ivu : Integrable (fun z => v z * du (t,z)) ν := by
    rw [hν]
    exact ((sg.mul su).continuous.continuousOn.mul (cslice cdu)).integrableOn_compact hc
  have iweight : Integrable (fun z => dg (t,z) * (u (t,z))^2) ν := by
    rw [hν]
    exact ((cslice cdg).mul (su.continuous.continuousOn.pow 2)).integrableOn_compact hc
  have idiv : Integrable (fun z => v z * (partialX X z + partialY Y z)) ν :=
    continuous_rect_integrable Lx Ly (fun x y => v (x,y) * (partialX X (x,y) + partialY Y (x,y)))
      ((sg.mul su).continuous.mul ((smooth_partialX X sX).continuous.add (smooth_partialY Y sY).continuous))
  have hs := hsource v (sg.mul su) (pg.mul pu)
  simp_rw [mul_sub] at hs
  rw [integral_sub ivu idiv, tangent_divergence_pairing Lx Ly hx hy v X Y (sg.mul su) sX sY
    (pg.mul pu) pX pY] at hs
  change HasDerivAt _ (∫ z, 2 * (v z * du (t,z)) + dg (t,z) * (u (t,z))^2 ∂ν) t at htd
  rw [integral_add (ivu.const_mul 2) iweight, integral_const_mul] at htd
  convert htd using 1
  linarith only [hs]

end DufetelleMath.MathematicalFinance
