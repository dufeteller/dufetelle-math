/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.SmoothDivergence
import LSV.TorusData

/-! Periodic relative-entropy testing of the divergence currents. The
calculus uses first derivatives of the currents and densities. -/

open MeasureTheory Set

noncomputable section

namespace LSV

/-- The relative entropy time integrand, applied to two divergence
terms in one periodic coordinate, equals the relative-score pairing
with the difference of the two density-normalized currents. -/
theorem periodic_relative_flux_pairing (L : ℝ) (hL : 0 ≤ L)
    (p₁ p₂ p₁' p₂' J₁ J₂ J₁' J₂' : ℝ → ℝ)
    (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x)
    (pp₁ : Function.Periodic p₁ L) (pp₂ : Function.Periodic p₂ L)
    (pJ₁ : Function.Periodic J₁ L) (pJ₂ : Function.Periodic J₂ L)
    (dp₁ : ∀ x, HasDerivAt p₁ (p₁' x) x) (dp₂ : ∀ x, HasDerivAt p₂ (p₂' x) x)
    (dJ₁ : ∀ x, HasDerivAt J₁ (J₁' x) x) (dJ₂ : ∀ x, HasDerivAt J₂ (J₂' x) x)
    (cp₁' : Continuous p₁') (cp₂' : Continuous p₂') (cJ₁' : Continuous J₁') (cJ₂' : Continuous J₂') :
    (∫ x in Icc 0 L, J₁' x*(1+Real.log (p₁ x/p₂ x))-(p₁ x/p₂ x)*J₂' x) =
      -(∫ x in Icc 0 L, (p₁' x/p₁ x-p₂' x/p₂ x)*(J₁ x-(p₁ x/p₂ x)*J₂ x)) := by
  let r := fun x => p₁ x/p₂ x
  let h := fun x => 1+Real.log (r x)
  let score := fun x => p₁' x/p₁ x-p₂' x/p₂ x
  have cp₁ : Continuous p₁ := (show Differentiable ℝ p₁ from fun x => (dp₁ x).differentiableAt).continuous
  have cp₂ : Continuous p₂ := (show Differentiable ℝ p₂ from fun x => (dp₂ x).differentiableAt).continuous
  have cr : Continuous r := cp₁.div cp₂ (fun x => (hp₂ x).ne')
  have rp : Function.Periodic r L := pp₁.div pp₂
  have ph : Function.Periodic h L := fun x => by
    dsimp only [h]
    rw [rp x]
  have dh (x : ℝ) : HasDerivAt h (score x) x := by
    exact (log_quotient_derivative _ _ _ _ _ (dp₁ x) (dp₂ x) (hp₁ x) (hp₂ x)).const_add 1
  have dr (x : ℝ) : HasDerivAt r (r x*score x) x := by
    convert (dp₁ x).div (dp₂ x) (hp₂ x).ne' using 1
    dsimp [r,score]
    field_simp [(hp₁ x).ne',(hp₂ x).ne']
  have cs : Continuous score :=
    (cp₁'.div cp₁ (fun x => (hp₁ x).ne')).sub (cp₂'.div cp₂ (fun x => (hp₂ x).ne'))
  have ch : Continuous h := (show Differentiable ℝ h from fun x => (dh x).differentiableAt).continuous
  have c₁ : Continuous J₁ := (show Differentiable ℝ J₁ from fun x => (dJ₁ x).differentiableAt).continuous
  have c₂ : Continuous J₂ := (show Differentiable ℝ J₂ from fun x => (dJ₂ x).differentiableAt).continuous
  have h₁ := periodic_ibp_Icc h score J₁ J₁' L hL ph pJ₁ dh dJ₁ cs cJ₁'
  have h₂ := periodic_ibp_Icc r (fun x => r x*score x) J₂ J₂' L hL rp pJ₂ dr dJ₂ (cr.mul cs) cJ₂'
  change (∫ x in Icc 0 L, J₁' x*h x-r x*J₂' x) =
    -(∫ x in Icc 0 L, score x*(J₁ x-r x*J₂ x))
  have i₁ : IntegrableOn (fun x => h x*J₁' x) (Icc 0 L) := (ch.mul cJ₁').integrableOn_Icc
  have i₂ : IntegrableOn (fun x => r x*J₂' x) (Icc 0 L) := (cr.mul cJ₂').integrableOn_Icc
  have i₃ : IntegrableOn (fun x => score x*J₁ x) (Icc 0 L) := (cs.mul c₁).integrableOn_Icc
  have i₄ : IntegrableOn (fun x => r x*score x*J₂ x) (Icc 0 L) := ((cr.mul cs).mul c₂).integrableOn_Icc
  simp_rw [mul_comm (J₁' _) (h _)]
  rw [integral_sub i₁ i₂,h₁,h₂]
  have he (x : ℝ) : score x*(J₁ x-r x*J₂ x) = score x*J₁ x-r x*score x*J₂ x := by ring
  simp_rw [he]
  rw [integral_sub i₃ i₄]
  ring

open scoped ContDiff

theorem continuous_partialX_of_contDiff_one (p : ℝ × ℝ → ℝ) (hp : ContDiff ℝ 1 p) :
    Continuous (partialX p) :=
  ((hp.fderiv_right (show (0:ℕ∞ω)+1 ≤ 1 by norm_num)).clm_apply
    (contDiff_const (c := ((1,0) : ℝ × ℝ)))).continuous

theorem continuous_partialY_of_contDiff_one (p : ℝ × ℝ → ℝ) (hp : ContDiff ℝ 1 p) :
    Continuous (partialY p) :=
  ((hp.fderiv_right (show (0:ℕ∞ω)+1 ≤ 1 by norm_num)).clm_apply
    (contDiff_const (c := ((0,1) : ℝ × ℝ)))).continuous

theorem hasDerivAt_partialX_slice_of_contDiff_one (p : ℝ × ℝ → ℝ) (hp : ContDiff ℝ 1 p) (x y : ℝ) :
    HasDerivAt (fun s => p (s,y)) (partialX p (x,y)) x :=
  ((hp.differentiable (by norm_num) (x,y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem hasDerivAt_partialY_slice_of_contDiff_one (p : ℝ × ℝ → ℝ) (hp : ContDiff ℝ 1 p) (x y : ℝ) :
    HasDerivAt (fun s => p (x,s)) (partialY p (x,y)) y :=
  ((hp.differentiable (by norm_num) (x,y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

/-- The derivative integrand of the relative entropy on one spatial
rectangle is the sum of the two relative flux pairings. This uses
exactly (C¹) currents, as obtained from (C²) densities. -/
theorem rectangular_relative_flux_pairing (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (p₁ p₂ X₁ X₂ Y₁ Y₂ : ℝ × ℝ → ℝ)
    (hp₁ : ∀ z, 0 < p₁ z) (hp₂ : ∀ z, 0 < p₂ z)
    (pp₁ : PeriodicXY p₁ Lx Ly) (pp₂ : PeriodicXY p₂ Lx Ly)
    (pX₁ : ∀ y, Function.Periodic (fun x => X₁ (x,y)) Lx)
    (pX₂ : ∀ y, Function.Periodic (fun x => X₂ (x,y)) Lx)
    (pY₁ : ∀ x, Function.Periodic (fun y => Y₁ (x,y)) Ly)
    (pY₂ : ∀ x, Function.Periodic (fun y => Y₂ (x,y)) Ly)
    (cp₁ : ContDiff ℝ 1 p₁) (cp₂ : ContDiff ℝ 1 p₂)
    (cX₁ : ContDiff ℝ 1 X₁) (cX₂ : ContDiff ℝ 1 X₂)
    (cY₁ : ContDiff ℝ 1 Y₁) (cY₂ : ContDiff ℝ 1 Y₂) :
    let r := fun z => p₁ z/p₂ z
    let h := fun z => 1+Real.log (r z)
    let hx := fun z => partialX p₁ z/p₁ z-partialX p₂ z/p₂ z
    let hy := fun z => partialY p₁ z/p₁ z-partialY p₂ z/p₂ z
    rectIntegral Lx Ly (fun x y =>
      (partialX X₁ (x,y)+partialY Y₁ (x,y))*h (x,y)-
        r (x,y)*(partialX X₂ (x,y)+partialY Y₂ (x,y))) =
      -rectIntegral Lx Ly (fun x y => hx (x,y)*(X₁ (x,y)-r (x,y)*X₂ (x,y)))-
        rectIntegral Lx Ly (fun x y => hy (x,y)*(Y₁ (x,y)-r (x,y)*Y₂ (x,y))) := by
  intro r h hx hy
  let A := fun z => partialX X₁ z*h z-r z*partialX X₂ z
  let B := fun z => partialY Y₁ z*h z-r z*partialY Y₂ z
  let C := fun z => hx z*(X₁ z-r z*X₂ z)
  let D := fun z => hy z*(Y₁ z-r z*Y₂ z)
  have cr : Continuous r := cp₁.continuous.div cp₂.continuous (fun z => (hp₂ z).ne')
  have ch : Continuous h := continuous_const.add (cr.log (fun z => (div_pos (hp₁ z) (hp₂ z)).ne'))
  have cA : Continuous A := ((continuous_partialX_of_contDiff_one X₁ cX₁).mul ch).sub (cr.mul (continuous_partialX_of_contDiff_one X₂ cX₂))
  have cB : Continuous B := ((continuous_partialY_of_contDiff_one Y₁ cY₁).mul ch).sub (cr.mul (continuous_partialY_of_contDiff_one Y₂ cY₂))
  have cx : Continuous hx :=
    ((continuous_partialX_of_contDiff_one p₁ cp₁).div cp₁.continuous (fun z => (hp₁ z).ne')).sub
      ((continuous_partialX_of_contDiff_one p₂ cp₂).div cp₂.continuous (fun z => (hp₂ z).ne'))
  have cy : Continuous hy :=
    ((continuous_partialY_of_contDiff_one p₁ cp₁).div cp₁.continuous (fun z => (hp₁ z).ne')).sub
      ((continuous_partialY_of_contDiff_one p₂ cp₂).div cp₂.continuous (fun z => (hp₂ z).ne'))
  have cC : Continuous C := cx.mul (cX₁.continuous.sub (cr.mul cX₂.continuous))
  have cD : Continuous D := cy.mul (cY₁.continuous.sub (cr.mul cY₂.continuous))
  have hAC : rectIntegral Lx Ly (fun x y => A (x,y)) = -rectIntegral Lx Ly (fun x y => C (x,y)) := by
    rw [rectIntegral_swap Lx Ly (fun x y => A (x,y)) cA,rectIntegral_swap Lx Ly (fun x y => C (x,y)) cC]
    unfold rectIntegral
    rw [← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ (fun y => ?_)
    exact periodic_relative_flux_pairing Lx hLx _ _ _ _ _ _ _ _
      (fun x => hp₁ (x,y)) (fun x => hp₂ (x,y)) (pp₁.1 y) (pp₂.1 y) (pX₁ y) (pX₂ y)
      (fun x => hasDerivAt_partialX_slice_of_contDiff_one p₁ cp₁ x y) (fun x => hasDerivAt_partialX_slice_of_contDiff_one p₂ cp₂ x y)
      (fun x => hasDerivAt_partialX_slice_of_contDiff_one X₁ cX₁ x y) (fun x => hasDerivAt_partialX_slice_of_contDiff_one X₂ cX₂ x y)
      ((continuous_partialX_of_contDiff_one p₁ cp₁).comp (continuous_id.prodMk continuous_const))
      ((continuous_partialX_of_contDiff_one p₂ cp₂).comp (continuous_id.prodMk continuous_const))
      ((continuous_partialX_of_contDiff_one X₁ cX₁).comp (continuous_id.prodMk continuous_const))
      ((continuous_partialX_of_contDiff_one X₂ cX₂).comp (continuous_id.prodMk continuous_const))
  have hBD : rectIntegral Lx Ly (fun x y => B (x,y)) = -rectIntegral Lx Ly (fun x y => D (x,y)) := by
    unfold rectIntegral
    rw [← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ (fun x => ?_)
    exact periodic_relative_flux_pairing Ly hLy _ _ _ _ _ _ _ _
      (fun y => hp₁ (x,y)) (fun y => hp₂ (x,y)) (pp₁.2 x) (pp₂.2 x) (pY₁ x) (pY₂ x)
      (fun y => hasDerivAt_partialY_slice_of_contDiff_one p₁ cp₁ x y) (fun y => hasDerivAt_partialY_slice_of_contDiff_one p₂ cp₂ x y)
      (fun y => hasDerivAt_partialY_slice_of_contDiff_one Y₁ cY₁ x y) (fun y => hasDerivAt_partialY_slice_of_contDiff_one Y₂ cY₂ x y)
      ((continuous_partialY_of_contDiff_one p₁ cp₁).comp (continuous_const.prodMk continuous_id))
      ((continuous_partialY_of_contDiff_one p₂ cp₂).comp (continuous_const.prodMk continuous_id))
      ((continuous_partialY_of_contDiff_one Y₁ cY₁).comp (continuous_const.prodMk continuous_id))
      ((continuous_partialY_of_contDiff_one Y₂ cY₂).comp (continuous_const.prodMk continuous_id))
  have he (x y : ℝ) : (partialX X₁ (x,y)+partialY Y₁ (x,y))*h (x,y)-
      r (x,y)*(partialX X₂ (x,y)+partialY Y₂ (x,y)) = A (x,y)+B (x,y) := by
    dsimp only [A,B]
    ring
  simp_rw [he]
  rw [rectIntegral_add Lx Ly (fun x y => A (x,y)) (fun x y => B (x,y)) cA cB,hAC,hBD]
  rfl

/-- The price-current difference uses the conditional logarithmic
derivatives of the two separate calibrations. -/
theorem relative_price_current_identity (a₁ a₂ f₁ f₂ m₁ m₂ b : ℝ) :
    a₁*(f₁-m₁+b)/2-a₂*(f₂-m₂+b)/2 =
      a₁*((f₁-f₂)-(m₁-m₂))/2+(a₁-a₂)*(f₂-m₂+b)/2 := by
  ring

/-- The mixed current separates the difference of the factor scores and
the difference of the two reciprocal roots of the conditional moment. -/
theorem relative_mixed_current_identity (k ky r₁ r₂ g₁ g₂ : ℝ) :
    r₁*(ky+k*g₁)-r₂*(ky+k*g₂) =
      k*r₁*(g₁-g₂)+(r₁-r₂)*(ky+k*g₂) := by
  ring

/-- The common factor drift and the derivative of the factor variance
cancel in the relative factor current. -/
theorem relative_factor_current_identity (η g₁ g₂ d : ℝ) :
    (η^2*g₁/2+d)-(η^2*g₂/2+d) = η^2*(g₁-g₂)/2 := by
  ring

end LSV
