/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! Differentiating the inverse Gaussian terminal coordinate in a shock direction. -/

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

/-- Differentiation at fixed terminal value moves the reserved Gaussian
coordinate by the negative height response divided by the terminal Jacobian. -/
theorem hasDerivAt_gaussianTerminal_parameter_inverse
    (F : ℝ → ℝ ≃o ℝ) (J : ℝ → ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (hJ : ∀ t z, m ≤ J t z) (hF : ∀ t z, HasDerivAt (F t) (J t z) z)
    (θ r k : ℝ) :
    let g := (F θ).symm r
    let j := J θ g
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    HasFDerivAt (fun z : ℝ × ℝ => F z.1 z.2) (k • fst+j • snd) (θ,g) →
    HasDerivAt (fun t => (F t).symm r) (-k/j) θ := by
  intro g j fst snd hZ
  have hj : 0 < j := hm.trans_le (hJ θ g)
  have hInverse (t a : ℝ) : HasDerivAt (F t).symm ((J t ((F t).symm a))⁻¹) a :=
    (hF t ((F t).symm a)).of_local_left_inverse (F t).symm.continuous.continuousAt
      ((hm.trans_le (hJ t _)).ne') (Eventually.of_forall (F t).apply_symm_apply)
  have hLipschitz (t a b : ℝ) : ‖(F t).symm a-(F t).symm b‖ ≤ m⁻¹*‖a-b‖ := by
    apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hInverse t s).differentiableAt) _ (mem_univ b) (mem_univ a)
    intro s _
    rw [(hInverse t s).deriv,Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans (hJ t _)))]
    exact (inv_le_inv₀ (hm.trans_le (hJ t _)) hm).mpr (hJ t _)
  let base : ℝ × ℝ := (θ,r)
  let inv := fun p : ℝ × ℝ => (p.1,(F p.1).symm p.2)
  have hFbase : F θ g = r := (F θ).apply_symm_apply r
  have hT : Tendsto (fun p : ℝ × ℝ => F p.1 g) (𝓝 base) (𝓝 r) := by
    have hP : ContinuousAt (fun p : ℝ × ℝ => (p.1,g)) base :=
      continuous_fst.continuousAt.prodMk continuous_const.continuousAt
    have hc : Tendsto (fun z : ℝ × ℝ => F z.1 z.2) (𝓝 (θ,g)) (𝓝 r) := by
      rw [← hFbase]
      exact hZ.continuousAt
    exact hc.comp (show Tendsto (fun p : ℝ × ℝ => (p.1,g)) (𝓝 base) (𝓝 (θ,g)) from hP)
  have hUpper : Tendsto (fun p : ℝ × ℝ => m⁻¹*‖p.2-F p.1 g‖) (𝓝 base) (𝓝 0) := by
    have hr : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 base) (𝓝 r) := continuous_snd.continuousAt
    simpa only [sub_self,norm_zero,mul_zero] using (hr.sub hT).norm.const_mul m⁻¹
  have hGC : ContinuousAt (fun p : ℝ × ℝ => (F p.1).symm p.2) base := by
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun p => norm_nonneg _) (fun p => ?_) hUpper
    simpa only [base,(F p.1).symm_apply_apply] using hLipschitz p.1 p.2 (F p.1 g)
  have hInvC : ContinuousAt inv base := continuous_fst.continuousAt.prodMk hGC
  let A := fst.prod (k • fst+j • snd)
  let B := fst.prod ((-k/j) • fst+j⁻¹ • snd)
  have hL : Function.LeftInverse B A := by
    intro p
    change (p.1,(-k/j)*p.1+j⁻¹*(k*p.1+j*p.2)) = p
    refine Prod.ext rfl ?_
    dsimp only
    field_simp [hj.ne']
    ring
  have hR : Function.RightInverse B A := by
    intro p
    change (p.1,k*p.1+j*((-k/j)*p.1+j⁻¹*p.2)) = p
    refine Prod.ext rfl ?_
    dsimp only
    field_simp [hj.ne']
    ring
  let C := ContinuousLinearEquiv.equivOfInverse A B hL hR
  have hMap : HasFDerivAt (fun p : ℝ × ℝ => (p.1,F p.1 p.2)) C.toContinuousLinearMap (inv base) :=
    fst.hasFDerivAt.prodMk hZ
  have hAt : HasFDerivAt inv C.symm.toContinuousLinearMap base :=
    hMap.of_local_left_inverse hInvC (Eventually.of_forall (fun p => Prod.ext rfl ((F p.1).apply_symm_apply p.2)))
  have hPath : HasDerivAt (fun t : ℝ => (t,r)) ((1 : ℝ),0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ r)
  have hInvD := hAt.comp_hasDerivAt θ hPath
  have hS := snd.hasFDerivAt.comp_hasDerivAt θ hInvD
  convert hS using 1
  · rfl
  · change -k/j = (-k/j)*1+j⁻¹*0
    rw [mul_one,mul_zero,add_zero]


/-- The nonlinear transported density has the manuscript's first score
when the terminal map and its Jacobian are differentiable in the shock parameter. -/
theorem hasDerivAt_gaussianTerminal_density_height
    (F : ℝ → ℝ ≃o ℝ) (J : ℝ → ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (hJ : ∀ t z, m ≤ J t z) (hF : ∀ t z, HasDerivAt (F t) (J t z) z)
    (θ r k Jk Jg : ℝ) :
    let g := (F θ).symm r
    let j := J θ g
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    HasFDerivAt (fun z : ℝ × ℝ => F z.1 z.2) (k • fst+j • snd) (θ,g) →
    HasFDerivAt (fun z : ℝ × ℝ => J z.1 z.2) (Jk • fst+Jg • snd) (θ,g) →
    HasDerivAt (fun t => gaussianTransportDensity ((F t).symm r) (J t ((F t).symm r)))
      (gaussianTransportDensity g j*gaussianIntegrationByPartsWeight g (k/j) ((Jk*j-k*Jg)/j^2)) θ := by
  intro g j fst snd hZ hDZ
  have hG := hasDerivAt_gaussianTerminal_parameter_inverse F J hm hJ hF θ r k hZ
  have hPath := (hasDerivAt_id θ).prodMk hG
  have hDj : HasDerivAt (fun t => J t ((F t).symm r)) (Jk-Jg*k/j) θ := by
    have he := hDZ.comp_hasDerivAt θ hPath
    convert he using 1
    · rfl
    · change Jk-Jg*k/j = Jk*1+Jg*(-k/j)
      ring
  exact hasDerivAt_gaussianTransportDensity_score (hm.trans_le (hJ θ g)) rfl hG hDj


end DufetelleMath.MathematicalFinance
