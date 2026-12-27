/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.RelativeFluxPairing
import LSV.StrongExistence.ClassicalRelativeEntropyTime
import LSV.SpatialAdjointJetExpansion

/-! Spatial conditional differentiation for the classical regularity in
Proposition 15.10. Only two spatial derivatives of the density are used. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace LSV

/-- Differentiate a periodic price marginal under the factor integral
with one continuous spatial derivative. -/
theorem marginal_derivative_of_contDiff_one (L : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ 1 F) (x : ℝ) :
    HasDerivAt (marginal L F) (marginal L (partialX F) x) x :=
  hasDerivAt_integral_Icc (fun s y => F (s,y)) (fun s y => partialX F (s,y)) 0 L x
    hF.continuous (continuous_partialX_of_contDiff_one F hF)
    (hasDerivAt_partialX_slice_of_contDiff_one F hF)

/-- Two spatial derivatives suffice for twice differentiability of the
marginal. The second derivative uses the same marginal integral. -/
theorem marginal_contDiff_two (L : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (marginal L F) := by
  have hc : ContDiff ℝ 1 (partialX F) := spatialDirectionalPartial_contDiff_one (1,0) F hF
  have hs : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hD (x : ℝ) := marginal_derivative_of_contDiff_one L F hs x
  have hD' (x : ℝ) := marginal_derivative_of_contDiff_one L (partialX F) hc x
  have h₀ : Continuous (marginal L (partialX (partialX F))) :=
    continuous_parametric_integral_of_continuous (f := fun x y => partialX (partialX F) (x,y))
      (continuous_partialX_of_contDiff_one _ hc) isCompact_Icc
  have h₁ : ContDiff ℝ 1 (marginal L (partialX F)) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (hD' x).differentiableAt,?_⟩
    rwa [show deriv (marginal L (partialX F)) = marginal L (partialX (partialX F)) from
      funext (fun x => (hD' x).deriv)]
  rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiff_succ_iff_deriv]
  refine ⟨fun x => (hD x).differentiableAt,by simp,?_⟩
  rwa [show deriv (marginal L F) = marginal L (partialX F) from funext (fun x => (hD x).deriv)]

/-- The primitive densities and variance determine the normalizing
moment of the calibrated coefficient in the classical proof. -/
def classicalConditionalMoment (L : ℝ) (p v : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  marginal L (fun z => v z*p z) x/marginal L p x

private theorem classical_marginal_positive (L : ℝ) (hL : 0 < L)
    (f : ℝ × ℝ → ℝ) (cf : Continuous f) (hf : ∀ z, 0 < f z) (x : ℝ) :
    0 < marginal L f x := by
  have h := positive_period_integral (fun y => f (x,y)) L hL
    (cf.comp (continuous_const.prodMk continuous_id)) (fun y => hf (x,y))
  simpa only [marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le] using h

/-- On the fixed torus the conditional moment retains strict positivity,
periodicity, and the two spatial derivatives of the primitive density. -/
theorem classicalConditionalMoment_regular (Lx Ly : ℝ) (hLy : 0 < Ly)
    (p v : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p) (cv : ContDiff ℝ 2 v)
    (hp : ∀ z, 0 < p z) (hv : ∀ z, 0 < v z)
    (pp : PeriodicXY p Lx Ly) (pv : PeriodicXY v Lx Ly) :
    ContDiff ℝ 2 (classicalConditionalMoment Ly p v) ∧
      Function.Periodic (classicalConditionalMoment Ly p v) Lx ∧
      ∀ x, 0 < classicalConditionalMoment Ly p v x := by
  have nq := classical_marginal_positive Ly hLy p cp.continuous hp
  have nv := classical_marginal_positive Ly hLy (fun z => v z*p z) (cv.continuous.mul cp.continuous)
    (fun z => mul_pos (hv z) (hp z))
  have pvp : PeriodicXY (fun z => v z*p z) Lx Ly :=
    ⟨fun y => (pv.1 y).mul (pp.1 y),fun x => (pv.2 x).mul (pp.2 x)⟩
  exact ⟨(marginal_contDiff_two Ly _ (cv.mul cp)).div (marginal_contDiff_two Ly p cp)
    (fun x => (nq x).ne'),(periodic_marginal _ _ _ pvp.1).div (periodic_marginal _ _ _ pp.1),
    fun x => div_pos (nv x) (nq x)⟩

/-- Logarithmic differentiation of the quotient uses the variance
derivative as part of the numerator derivative. -/
theorem classicalConditionalMoment_log_derivative (L : ℝ) (hL : 0 < L)
    (p v : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 1 p) (cv : ContDiff ℝ 1 v)
    (hp : ∀ z, 0 < p z) (hv : ∀ z, 0 < v z) (x : ℝ) :
    let N := fun z => v z*p z
    HasDerivAt (fun s => Real.log (classicalConditionalMoment L p v s))
      (marginal L (partialX N) x/marginal L N x-
        marginal L (partialX p) x/marginal L p x) x := by
  intro N
  have cN : ContDiff ℝ 1 N := cv.mul cp
  exact log_quotient_derivative _ _ _ _ _
    (marginal_derivative_of_contDiff_one L N cN x) (marginal_derivative_of_contDiff_one L p cp x)
    (classical_marginal_positive L hL N cN.continuous (fun z => mul_pos (hv z) (hp z)) x)
    (classical_marginal_positive L hL p cp.continuous hp x)

/-- The conditional logarithmic derivative is the mean of the
price and variance scores under the tilted conditional density minus
the logarithmic derivative of the marginal. -/
theorem classical_log_moment_as_tilt_mean (L : ℝ) (hL : 0 < L)
    (p v : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 1 p) (cv : ContDiff ℝ 1 v)
    (hp : ∀ z, 0 < p z) (hv : ∀ z, 0 < v z) (x : ℝ) :
    deriv (fun s => Real.log (classicalConditionalMoment L p v s)) x =
      (∫ y in Icc 0 L, (v (x,y)*p (x,y)/marginal L (fun z => v z*p z) x)*
        (partialX p (x,y)/p (x,y)+partialX v (x,y)/v (x,y)))-
      marginal L (partialX p) x/marginal L p x := by
  rw [(classicalConditionalMoment_log_derivative L hL p v cp cv hp hv x).deriv]
  congr 1
  rw [marginal,← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  have hx := congrFun (spatialDirectionalPartial_mul (1,0) v p
    (cv.differentiable (by norm_num)) (cp.differentiable (by norm_num))) (x,y)
  change partialX (fun z => v z*p z) (x,y) = _ at hx
  dsimp only [spatialDirectionalPartial] at hx
  change partialX (fun z => v z*p z) (x,y) =
    partialX v (x,y)*p (x,y)+v (x,y)*partialX p (x,y) at hx
  change partialX (fun z => v z*p z) (x,y)/marginal L (fun z => v z*p z) x =
    (v (x,y)*p (x,y)/marginal L (fun z => v z*p z) x)*
      (partialX p (x,y)/p (x,y)+partialX v (x,y)/v (x,y))
  rw [hx]
  field_simp [(hp (x,y)).ne',(hv (x,y)).ne']
  ring

/-- Identity (15.29) uses only one continuous spatial derivative of
either density. Both conditional tilts are normalized by their own
variance moments. -/
theorem classical_relative_log_moment_derivative (L : ℝ) (hL : 0 < L)
    (p₁ p₂ v : ℝ × ℝ → ℝ) (c₁ : ContDiff ℝ 1 p₁) (c₂ : ContDiff ℝ 1 p₂) (cv : ContDiff ℝ 1 v)
    (h₁ : ∀ z, 0 < p₁ z) (h₂ : ∀ z, 0 < p₂ z) (hv : ∀ z, 0 < v z)
    (hq : marginal L p₁ = marginal L p₂) (x : ℝ) :
    let k₁ := fun y => v (x,y)*p₁ (x,y)/marginal L (fun z => v z*p₁ z) x
    let k₂ := fun y => v (x,y)*p₂ (x,y)/marginal L (fun z => v z*p₂ z) x
    let f₁ := fun y => partialX p₁ (x,y)/p₁ (x,y)
    let f₂ := fun y => partialX p₂ (x,y)/p₂ (x,y)
    let ℓ := fun y => partialX v (x,y)/v (x,y)
    deriv (fun s => Real.log (classicalConditionalMoment L p₁ v s)) x -
      deriv (fun s => Real.log (classicalConditionalMoment L p₂ v s)) x =
      (∫ y in Icc 0 L, k₁ y*(f₁ y-f₂ y)) +
        ∫ y in Icc 0 L, (k₁ y-k₂ y)*(f₂ y+ℓ y) := by
  intro k₁ k₂ f₁ f₂ ℓ
  have hc : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have ck₁ : Continuous k₁ := ((cv.mul c₁).continuous.comp hc).div_const _
  have ck₂ : Continuous k₂ := ((cv.mul c₂).continuous.comp hc).div_const _
  have cf₁ : Continuous f₁ := ((continuous_partialX_of_contDiff_one p₁ c₁).comp hc).div
    (c₁.continuous.comp hc) (fun y => (h₁ (x,y)).ne')
  have cf₂ : Continuous f₂ := ((continuous_partialX_of_contDiff_one p₂ c₂).comp hc).div
    (c₂.continuous.comp hc) (fun y => (h₂ (x,y)).ne')
  have cℓ : Continuous ℓ := ((continuous_partialX_of_contDiff_one v cv).comp hc).div
    (cv.continuous.comp hc) (fun y => (hv (x,y)).ne')
  have hq' : marginal L (partialX p₁) x = marginal L (partialX p₂) x := by
    rw [← (marginal_derivative_of_contDiff_one L p₁ c₁ x).deriv,
      ← (marginal_derivative_of_contDiff_one L p₂ c₂ x).deriv,hq]
  rw [classical_log_moment_as_tilt_mean L hL p₁ v c₁ cv h₁ hv x,
    classical_log_moment_as_tilt_mean L hL p₂ v c₂ cv h₂ hv x,hq,hq']
  change ((∫ y in Icc 0 L, k₁ y*(f₁ y+ℓ y))-_)-((∫ y in Icc 0 L, k₂ y*(f₂ y+ℓ y))-_)=_
  have hi₁ : IntegrableOn (fun y => k₁ y*(f₁ y+ℓ y)) (Icc 0 L) :=
    (ck₁.mul (cf₁.add cℓ)).integrableOn_Icc
  have hi₂ : IntegrableOn (fun y => k₂ y*(f₂ y+ℓ y)) (Icc 0 L) :=
    (ck₂.mul (cf₂.add cℓ)).integrableOn_Icc
  have hj₁ : IntegrableOn (fun y => k₁ y*(f₁ y-f₂ y)) (Icc 0 L) :=
    (ck₁.mul (cf₁.sub cf₂)).integrableOn_Icc
  have hj₂ : IntegrableOn (fun y => (k₁ y-k₂ y)*(f₂ y+ℓ y)) (Icc 0 L) :=
    ((ck₁.sub ck₂).mul (cf₂.add cℓ)).integrableOn_Icc
  rw [sub_sub_sub_cancel_right,← integral_sub hi₁ hi₂,← integral_add hj₁ hj₂]
  apply integral_congr_ae
  exact ae_of_all _ (fun _ => by ring)

/-- The factor integral of the classical calibrated price flux is the
prescribed scalar flux for that marginal. This works with variance
depending on both coordinates. -/
theorem classical_calibrated_price_flux_marginal (L : ℝ) (hL : 0 < L)
    (p v : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (cp : Continuous p) (cv : Continuous v)
    (hp : ∀ z, 0 < p z) (hv : ∀ z, 0 < v z) (x : ℝ) :
    marginal L (fun z => a z.1*(v z/classicalConditionalMoment L p v z.1)*p z) x =
      a x*marginal L p x := by
  let N := marginal L (fun z => v z*p z) x
  let q := marginal L p x
  let M := classicalConditionalMoment L p v x
  have hn : 0 < N := classical_marginal_positive L hL _ (cv.mul cp) (fun z => mul_pos (hv z) (hp z)) x
  have hq : 0 < q := classical_marginal_positive L hL p cp hp x
  have hM : M=N/q := rfl
  change (∫ y in Icc 0 L, a x*(v (x,y)/M)*p (x,y)) = a x*q
  have he (y : ℝ) : a x*(v (x,y)/M)*p (x,y) = (a x/M)*(v (x,y)*p (x,y)) := by ring
  simp_rw [he]
  rw [integral_const_mul]
  change ((a x/M)*N)=a x*q
  rw [hM]
  field_simp [hn.ne',hq.ne']

/-- Both factor divergences from the classical equation average to zero
on each period. The mixed divergence is handled after averaging its
inner factor derivative. -/
theorem marginal_partialY_zero (L : ℝ) (hL : 0 ≤ L)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    (hp : ∀ x, Function.Periodic (fun y => F (x,y)) L) :
    marginal L (partialY F) = 0 := by
  funext x
  have hc : Continuous (fun y => partialY F (x,y)) :=
    (continuous_partialY_of_contDiff_one F hF).comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := fun y => F (x,y)) (f' := fun y => partialY F (x,y))
    (fun y _ => hasDerivAt_partialY_slice_of_contDiff_one F hF x y) (hc.intervalIntegrable 0 L)
  change (∫ y in Icc 0 L, partialY F (x,y)) = 0
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL,h]
  rw [show F (x,L)=F (x,0) from by simpa only [zero_add] using hp x 0,sub_self]

theorem marginal_partialX_partialY_zero (L : ℝ) (hL : 0 ≤ L)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hp : ∀ x, Function.Periodic (fun y => F (x,y)) L) :
    marginal L (partialX (partialY F)) = 0 := by
  have hY : ContDiff ℝ 1 (partialY F) := spatialDirectionalPartial_contDiff_one (0,1) F hF
  funext x
  rw [← (marginal_derivative_of_contDiff_one L (partialY F) hY x).deriv,
    marginal_partialY_zero L hL F (hF.of_le (by norm_num)) hp]
  exact deriv_const x 0

/-- The spatial generator of the classical calibrated equation
projects onto the scalar forward generator. The mixed term and the
factor current integrate to zero by periodicity. -/
theorem classical_calibrated_generator_marginal (Lx Ly : ℝ) (hLy : 0 < Ly)
    (p v C Y : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    (cp : ContDiff ℝ 2 p) (cv : ContDiff ℝ 2 v) (ca : ContDiff ℝ 2 a)
    (cC : ContDiff ℝ 2 C) (cY : ContDiff ℝ 1 Y)
    (hp : ∀ z, 0 < p z) (hv : ∀ z, 0 < v z)
    (pp : PeriodicXY p Lx Ly) (pv : PeriodicXY v Lx Ly)
    (pC : ∀ x, Function.Periodic (fun y => C (x,y)) Ly)
    (pY : ∀ x, Function.Periodic (fun y => Y (x,y)) Ly) :
    let F := fun z => a z.1*(v z/classicalConditionalMoment Ly p v z.1)*p z
    let W := fun x => a x*marginal Ly p x
    marginal Ly (fun z => (partialX (partialX F) z+partialX F z)/2+
      partialX (partialY C) z+partialY Y z) =
      fun x => (deriv (deriv W) x+deriv W x)/2 := by
  intro F W
  obtain ⟨cM,_,pM⟩ := classicalConditionalMoment_regular Lx Ly hLy p v cp cv hp hv pp pv
  have cF : ContDiff ℝ 2 F :=
    ((ca.comp contDiff_fst).mul (cv.div (cM.comp contDiff_fst) (fun z => (pM z.1).ne'))).mul cp
  have cF₁ : ContDiff ℝ 1 F := cF.of_le (by norm_num)
  have cFx : ContDiff ℝ 1 (partialX F) := spatialDirectionalPartial_contDiff_one (1,0) F cF
  have cCy : ContDiff ℝ 1 (partialY C) := spatialDirectionalPartial_contDiff_one (0,1) C cC
  have hW : marginal Ly F = W :=
    funext (classical_calibrated_price_flux_marginal Ly hLy p v a cp.continuous cv.continuous hp hv)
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
  have i₁ : IntegrableOn (fun y => (partialX (partialX F) (x,y)+partialX F (x,y))/2) (Icc 0 Ly) :=
    ((((continuous_partialX_of_contDiff_one _ cFx).add (continuous_partialX_of_contDiff_one _ cF₁)).comp ci).div_const _).integrableOn_Icc
  have i₂ : IntegrableOn (fun y => partialX (partialY C) (x,y)) (Icc 0 Ly) :=
    ((continuous_partialX_of_contDiff_one _ cCy).comp ci).integrableOn_Icc
  have i₃ : IntegrableOn (fun y => partialY Y (x,y)) (Icc 0 Ly) :=
    ((continuous_partialY_of_contDiff_one _ cY).comp ci).integrableOn_Icc
  have i₄ : IntegrableOn (fun y => partialX (partialX F) (x,y)) (Icc 0 Ly) :=
    ((continuous_partialX_of_contDiff_one _ cFx).comp ci).integrableOn_Icc
  have i₅ : IntegrableOn (fun y => partialX F (x,y)) (Icc 0 Ly) :=
    ((continuous_partialX_of_contDiff_one _ cF₁).comp ci).integrableOn_Icc
  change (∫ y in Icc 0 Ly, (partialX (partialX F) (x,y)+partialX F (x,y))/2+
    partialX (partialY C) (x,y)+partialY Y (x,y)) = _
  have i₁₂ : IntegrableOn (fun y => (partialX (partialX F) (x,y)+partialX F (x,y))/2+
      partialX (partialY C) (x,y)) (Icc 0 Ly) := i₁.add i₂
  rw [integral_add i₁₂ i₃,integral_add i₁ i₂,integral_div,integral_add i₄ i₅]
  change ((marginal Ly (partialX (partialX F)) x+marginal Ly (partialX F) x)/2+
    marginal Ly (partialX (partialY C)) x)+marginal Ly (partialY Y) x = _
  rw [hWxx,hWx,marginal_partialX_partialY_zero Ly hLy.le C cC pC,marginal_partialY_zero Ly hLy.le Y cY pY]
  simp

/-- Projection of the forward equation with the time derivative at an
interior time. This is the scalar marginal equation used in Proposition
15.10, with the original calibrated coefficient. -/
theorem classical_calibrated_marginal_forward (p D : ℝ × (ℝ × ℝ) → ℝ)
    {Lx Ly l r t x : ℝ} (hLy : 0 < Ly) (hl : l < t) (hr : t < r) (hx : x ∈ Icc 0 Lx)
    (hp : ContinuousOn p (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hD : ContinuousOn D (Icc l r ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hd : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
      HasDerivAt (fun u => p (u,z)) (D (s,z)) s)
    (v C Y : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    (cp : ContDiff ℝ 2 (fun z => p (t,z))) (cv : ContDiff ℝ 2 v) (ca : ContDiff ℝ 2 a)
    (cC : ContDiff ℝ 2 C) (cY : ContDiff ℝ 1 Y)
    (hpt : ∀ z, 0 < p (t,z)) (hv : ∀ z, 0 < v z)
    (pp : PeriodicXY (fun z => p (t,z)) Lx Ly) (pv : PeriodicXY v Lx Ly)
    (pC : ∀ x, Function.Periodic (fun y => C (x,y)) Ly)
    (pY : ∀ x, Function.Periodic (fun y => Y (x,y)) Ly)
    (hEq : let F := fun z => a z.1*(v z/classicalConditionalMoment Ly (fun w => p (t,w)) v z.1)*p (t,z)
      ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
        D (t,z) = (partialX (partialX F) z+partialX F z)/2+partialX (partialY C) z+partialY Y z) :
    let W := fun x => a x*marginal Ly (fun z => p (t,z)) x
    HasDerivAt (fun s => marginal Ly (fun z => p (s,z)) x)
      ((deriv (deriv W) x+deriv W x)/2) t := by
  intro W
  let F := fun z : ℝ × ℝ => a z.1*(v z/classicalConditionalMoment Ly (fun w => p (t,w)) v z.1)*p (t,z)
  apply (classical_marginal_hasDerivAt p D hl hr hx hp hD hd).congr_deriv
  calc
    (∫ y in Icc 0 Ly, D (t,(x,y))) =
        marginal Ly (fun z => (partialX (partialX F) z+partialX F z)/2+
          partialX (partialY C) z+partialY Y z) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact hEq (x,y) ⟨hx,hy⟩
    _ = _ := congrFun (classical_calibrated_generator_marginal Lx Ly hLy (fun z => p (t,z)) v C Y a
      cp cv ca cC cY hpt hv pp pv pC pY) x

end LSV
