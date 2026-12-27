/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianTerminalSmoothInverse
import DufetelleMath.MathematicalFinance.GaussianTransportMixedDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The first two density derivatives of a smooth Gaussian transport along a scalar control line. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace DufetelleMath.MathematicalFinance

private theorem real_prod_clm_apply_eq (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u,v) = u*L (1,0)+v*L (0,1) := by
  have he : (u,v) = u • ((1 : ℝ),0)+v • ((0 : ℝ),1) := by
    ext <;> simp [smul_eq_mul]
  rw [he,map_add,map_smul,map_smul]
  rfl

/-- The first relative score of a jointly smooth terminal family,
expressed in the genuine partial derivatives of its transport and
Jacobian. The reciprocal Jacobian only needs to exist at the fixing. -/
theorem hasDerivAt_smooth_gaussian_height_score
    (F : ℝ → ℝ ≃o ℝ) (J : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun z : ℝ × ℝ => F z.1 z.2))
    (hJ : ∀ θ g, HasDerivAt (F θ) (J θ g) g) (hPos : ∀ θ g, 0 < J θ g)
    (θ y : ℝ) :
    let g := (F θ).symm y
    let j := J θ g
    let P := fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (θ,g) (1,0)
    let Jθ := fderiv ℝ (fun z : ℝ × ℝ => J z.1 z.2) (θ,g) (1,0)
    let Jg := fderiv ℝ (fun z : ℝ × ℝ => J z.1 z.2) (θ,g) (0,1)
    HasDerivAt (fun t => gaussianTransportDensity ((F t).symm y) (J t ((F t).symm y)))
      (gaussianTransportDensity g j*gaussianIntegrationByPartsWeight g (P/j) ((Jθ*j-P*Jg)/j^2)) θ := by
  intro g j P Jθ Jg
  let f := fun z : ℝ × ℝ => F z.1 z.2
  let jac := fun z : ℝ × ℝ => J z.1 z.2
  have hD : HasFDerivAt f (fderiv ℝ f (θ,g)) (θ,g) :=
    ((hF.differentiable (by norm_num)) (θ,g)).hasFDerivAt
  have hSub : HasDerivAt (fun v : ℝ => (θ,v)) ((0 : ℝ),1) g :=
    (hasDerivAt_const g θ).prodMk (hasDerivAt_id g)
  have hGJ : fderiv ℝ f (θ,g) (0,1) = j :=
    ((hD.comp_hasDerivAt g hSub).unique (hJ θ g))
  have hj : 0 < j := hPos θ g
  let inv := fun t => (F t).symm y
  have hInv : ContDiffAt ℝ 2 inv θ := by
    have hI := contDiffAt_gaussianTerminal_inverse_family F (θ,y) (by norm_num : (2 : ℕ∞ω) ≠ 0)
      hj.ne' hF.contDiffAt (hJ θ g)
    have hComp : ContDiffAt ℝ 2 (fun v : ℝ => (v,y)) θ :=
      (contDiff_id.prodMk (contDiff_const (c := y))).contDiffAt
    exact hI.comp θ hComp
  have hId : HasDerivAt inv (deriv inv θ) θ := (hInv.differentiableAt (by norm_num)).hasDerivAt
  have hPair := (hasDerivAt_id θ).prodMk hId
  have hRoot := hD.comp_hasDerivAt θ hPair
  have hZero : fderiv ℝ f (θ,g) (1,deriv inv θ) = 0 := by
    have he : (f ∘ fun t => (id t, inv t)) = fun _ : ℝ => y :=
      funext (fun t => (F t).apply_symm_apply y)
    rw [he] at hRoot
    exact hRoot.unique (hasDerivAt_const θ y)
  rw [real_prod_clm_apply_eq,one_mul,hGJ] at hZero
  have hInvD : HasDerivAt inv (-P/j) θ := by
    have he : deriv inv θ = -P/j := by
      apply (eq_div_iff hj.ne').mpr
      change P+deriv inv θ*j = 0 at hZero
      linarith only [hZero]
    exact he ▸ hId
  have hJac : ∀ p : ℝ × ℝ, fderiv ℝ f p (0,1) = jac p := by
    intro p
    have hS : HasDerivAt (fun v : ℝ => (p.1,v)) ((0 : ℝ),1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hd := ((hF.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2 hS)
    change HasDerivAt (F p.1) _ p.2 at hd
    exact hd.unique (hJ p.1 p.2)
  have hJac₁ : ContDiff ℝ 1 jac := by
    have hL := (hF.contDiff_fderiv_apply (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).comp
      (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ),1))))
    change ContDiff ℝ 1 (fun x : ℝ × ℝ => fderiv ℝ f x (0,1)) at hL
    rwa [funext hJac] at hL
  have hDj := ((hJac₁.differentiable (by norm_num) (θ,g)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_id θ).prodMk hInvD))
  have hDj' : HasDerivAt (fun t => J t (inv t)) (Jθ-Jg*P/j) θ := by
    convert hDj using 1
    · rfl
    · rw [real_prod_clm_apply_eq,one_mul]
      change _ = Jθ+(-P/j)*Jg
      ring
  exact hasDerivAt_gaussianTransportDensity_score hj rfl hInvD hDj'

private theorem fderiv_partial_symmetric {f : ℝ × ℝ → ℝ}
    (h : ContDiff ℝ 2 f) (p u v : ℝ × ℝ) :
    fderiv ℝ (fun x => fderiv ℝ f x u) p v =
      fderiv ℝ (fun x => fderiv ℝ f x v) p u := by
  have hC : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1+1) f from h)).2.2
  have hD := ((hC.differentiable (by norm_num)) p).hasFDerivAt
  have hU := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp p hD).fderiv
  have hV := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hD).fderiv
  change fderiv ℝ (fun x => fderiv ℝ f x u) p = _ at hU
  change fderiv ℝ (fun x => fderiv ℝ f x v) p = _ at hV
  rw [hU,hV]
  exact h.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness]) v u

private theorem hasDerivAt_along_terminal_inverse
    {H : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {θ z : ℝ}
    (hH : DifferentiableAt ℝ H (θ,g θ)) (hg : HasDerivAt g z θ) :
    HasDerivAt (fun t => H (t,g t))
      (fderiv ℝ H (θ,g θ) (1,0)+z*fderiv ℝ H (θ,g θ) (0,1)) θ := by
  have h := hH.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk hg)
  rw [real_prod_clm_apply_eq,one_mul] at h
  exact h

/-- The second relative density score on a scalar control line is the
mixed-flux formula with both directions set to that line. All jets are
genuine partial derivatives of the terminal transport. -/
theorem hasDerivAt_smooth_gaussian_second_score
    (F : ℝ → ℝ ≃o ℝ) (J : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 z.2))
    (hJ : ∀ θ g, HasDerivAt (F θ) (J θ g) g) (hPos : ∀ θ g, 0 < J θ g)
    (θ y : ℝ) :
    let inv := fun t => (F t).symm y
    let density := fun t => gaussianTransportDensity (inv t) (J t (inv t))
    let f := fun z : ℝ × ℝ => F z.1 z.2
    let jac := fun z : ℝ × ℝ => J z.1 z.2
    let k := fun H (z : ℝ × ℝ) => fderiv ℝ H z ((1 : ℝ),0)
    let g := fun H (z : ℝ × ℝ) => fderiv ℝ H z ((0 : ℝ),1)
    let z := (θ,inv θ)
    let j := jac z
    let P := k f z
    let P₁ := k jac z
    let P₂ := k (g jac) z
    let A₀ := P*P
    let A₁ := P₁*P+P*P₁
    let A₂ := P₂*P+2*P₁*P₁+P*P₂
    let Y := A₀/j
    let Y₁ := A₁/j-A₀*g jac z/j^2
    let Y₂ := A₂/j-2*A₁*g jac z/j^2-A₀*g (g jac) z/j^2+2*A₀*(g jac z)^2/j^3
    let I := gaussianIntegrationByPartsWeight (inv θ)
    let flux := k (k f) z+I Y Y₁
    let flux₁ := k (k jac) z+Y+I Y₁ Y₂
    HasDerivAt (deriv density)
      (density θ*I (flux/j) (flux₁/j-flux*g jac z/j^2)) θ := by
  intro inv density f jac k g z j P P₁ P₂ A₀ A₁ A₂ Y Y₁ Y₂ I flux flux₁
  have hF₂ : ContDiff ℝ 2 f := hF.of_le (by norm_num)
  have hJac (p : ℝ × ℝ) : g f p = jac p := by
    have hs : HasDerivAt (fun v : ℝ => (p.1,v)) ((0 : ℝ),1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := ((hF₂.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2 hs)
    change HasDerivAt (F p.1) (g f p) p.2 at h
    exact h.unique (hJ p.1 p.2)
  have hJac₂ : ContDiff ℝ 2 jac := by
    rw [← funext hJac]
    exact (hF.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hP₂ : ContDiff ℝ 2 (k f) :=
    (hF.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hJθ₁ : ContDiff ℝ 1 (k jac) :=
    (hJac₂.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hJg₁ : ContDiff ℝ 1 (g jac) :=
    (hJac₂.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hCross (p : ℝ × ℝ) : g (k f) p = k jac p := by
    have h := fderiv_partial_symmetric hF₂ p (1,0) (0,1)
    change g (k f) p = k (g f) p at h
    rwa [funext hJac] at h
  have hCross' (p : ℝ × ℝ) : g (k jac) p = k (g jac) p :=
    fderiv_partial_symmetric hJac₂ p (1,0) (0,1)
  have hj : 0 < j := hPos θ (inv θ)
  have hInv : ContDiffAt ℝ 3 inv θ := by
    have hs : ContDiffAt ℝ 3 (fun t : ℝ => (t,y)) θ :=
      (contDiff_id.prodMk (contDiff_const (c := y))).contDiffAt
    exact (contDiffAt_gaussianTerminal_inverse_family F (θ,y) (by norm_num)
      hj.ne' hF.contDiffAt (hJ θ (inv θ))).comp θ hs
  have hInv' : HasDerivAt inv (-P/j) θ := by
    have hi := (hInv.differentiableAt (by norm_num)).hasDerivAt
    have hf := hasDerivAt_along_terminal_inverse
      (H := f) (hF₂.differentiable (by norm_num) z) hi
    have he : (fun t => f (t,inv t)) = fun _ : ℝ => y :=
      funext (fun t => (F t).apply_symm_apply y)
    rw [he] at hf
    have h := hf.unique (hasDerivAt_const θ y)
    change P+(deriv inv θ)*g f z = 0 at h
    rw [hJac z] at h
    have h₀ : deriv inv θ = -P/j := (eq_div_iff hj.ne').mpr (by linarith only [h])
    exact h₀ ▸ hi
  have hJacPath : HasDerivAt (fun t => jac (t,inv t)) (P₁-g jac z*P/j) θ := by
    have h := hasDerivAt_along_terminal_inverse (hJac₂.differentiable (by norm_num) z) hInv'
    convert h using 1
    change P₁-g jac z*P/j = P₁+(-P/j)*g jac z
    ring
  have hQ : HasDerivAt (fun t => k f (t,inv t)) (k (k f) z-P₁*P/j) θ := by
    have h := hasDerivAt_along_terminal_inverse (hP₂.differentiable (by norm_num) z) hInv'
    convert h using 1
    change k (k f) z-P₁*P/j = k (k f) z+(-P/j)*g (k f) z
    rw [hCross]
    ring
  have hQ₁ : HasDerivAt (fun t => k jac (t,inv t)) (k (k jac) z-P₂*P/j) θ := by
    have h := hasDerivAt_along_terminal_inverse (hJθ₁.differentiable (by norm_num) z) hInv'
    convert h using 1
    change k (k jac) z-P₂*P/j = k (k jac) z+(-P/j)*g (k jac) z
    rw [hCross']
    ring
  have hAg : HasDerivAt (fun t => g jac (t,inv t)) (P₂-g (g jac) z*P/j) θ := by
    have h := hasDerivAt_along_terminal_inverse (hJg₁.differentiable (by norm_num) z) hInv'
    convert h using 1
    change P₂-g (g jac) z*P/j = P₂+(-P/j)*g (g jac) z
    ring
  have h := hasDerivAt_gaussianTransportDensity_mixed_score
    (g := inv) (J := fun t => jac (t,inv t)) (q := fun t => k f (t,inv t))
    (A := fun t => g jac (t,inv t)) (θ := θ) (P := P) (P₁ := P₁) (P₂ := P₂)
    (Q₁ := P₁) (Q₂ := P₂) (Zkl := k (k f) z) (Zgkl := k (k jac) z) (B := g (g jac) z)
    (q₁ := fun t => k jac (t,inv t)) hj hInv' hJacPath hQ rfl hQ₁ hAg
  have hEq : (fun t => gaussianTransportDensity (inv t) (jac (t,inv t))*
      gaussianIntegrationByPartsWeight (inv t) (k f (t,inv t)/jac (t,inv t))
        (k jac (t,inv t)/jac (t,inv t)-k f (t,inv t)*g jac (t,inv t)/(jac (t,inv t))^2)) =
      deriv density := by
    funext t
    have he := (hasDerivAt_smooth_gaussian_height_score F J hF₂ hJ hPos t y).deriv
    change deriv density t = _ at he
    rw [he]
    congr 2
    field_simp [(hPos t (inv t)).ne']
    rfl
  change HasDerivAt _ (density θ*I (flux/j) (flux₁/j-flux*g jac z/j^2)) θ at h
  rw [← hEq]
  exact h

/-- At a fixing generated by a terminal transport, its first and
second density scores use the original reserve and the actual jets
there. The density is differentiated with its terminal argument held fixed. -/
theorem smooth_gaussian_density_relative_derivs_at_forward
    (F : ℝ → ℝ ≃o ℝ) (J : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 z.2))
    (hJ : ∀ θ g, HasDerivAt (F θ) (J θ g) g) (hPos : ∀ θ g, 0 < J θ g)
    (θ g : ℝ) :
    let y := F θ g
    let density := fun t => gaussianTransportDensity ((F t).symm y) (J t ((F t).symm y))
    let f := fun z : ℝ × ℝ => F z.1 z.2
    let jac := fun z : ℝ × ℝ => J z.1 z.2
    let k := fun H (z : ℝ × ℝ) => fderiv ℝ H z ((1 : ℝ),0)
    let s := fun H (z : ℝ × ℝ) => fderiv ℝ H z ((0 : ℝ),1)
    let p := (θ,g)
    let i := (J θ g)⁻¹
    let j₁ := s jac p
    let j₂ := s (s jac) p
    let P := k f p
    let P₁ := k jac p
    let P₂ := k (s jac) p
    let A₀ := P*P
    let A₁ := P₁*P+P*P₁
    let A₂ := P₂*P+2*P₁*P₁+P*P₂
    let Y := A₀*i
    let Y₁ := A₁*i-A₀*j₁*i^2
    let Y₂ := A₂*i-2*A₁*j₁*i^2-A₀*j₂*i^2+2*A₀*j₁^2*i^3
    let I := gaussianIntegrationByPartsWeight g
    let flux := k (k f) p+I Y Y₁
    let flux₁ := k (k jac) p+Y+I Y₁ Y₂
    deriv density θ/density θ = I (P*i) (P₁*i-P*j₁*i^2) ∧
      deriv (deriv density) θ/density θ = I (flux*i) (flux₁*i-flux*j₁*i^2) := by
  intro y density f jac k s p i j₁ j₂ P P₁ P₂ A₀ A₁ A₂ Y Y₁ Y₂ I flux flux₁
  have hInv : (F θ).symm y = g := (F θ).symm_apply_apply g
  have hDensity : 0 < density θ := by
    dsimp only [density]
    rw [hInv]
    exact div_pos (gaussianPDFReal_pos _ _ g one_ne_zero) (hPos θ g)
  have h₁ := (hasDerivAt_smooth_gaussian_height_score F J (hF.of_le (by norm_num)) hJ hPos θ y).deriv
  have h₂ := (hasDerivAt_smooth_gaussian_second_score F J hF hJ hPos θ y).deriv
  have h₁' : deriv density θ = density θ*I (P*i) (P₁*i-P*j₁*i^2) := by
    conv at h₁ => lhs; change deriv density θ
    rw [hInv] at h₁
    change deriv density θ = gaussianTransportDensity g (J θ g)*I (P/(J θ g))
      ((P₁*J θ g-P*j₁)/(J θ g)^2) at h₁
    have he : (P₁*J θ g-P*j₁)/(J θ g)^2 = P₁*i-P*j₁*i^2 := by
      dsimp only [i]
      field_simp [(hPos θ g).ne']
    rw [he,div_eq_mul_inv] at h₁
    have heD : density θ = gaussianTransportDensity g (J θ g) := by dsimp only [density]; rw [hInv]
    rwa [← heD] at h₁
  have h₂' : deriv (deriv density) θ = density θ*I (flux*i) (flux₁*i-flux*j₁*i^2) := by
    dsimp only at h₂
    conv at h₂ => lhs; change deriv (deriv density) θ
    rw [hInv] at h₂
    simp only [div_eq_mul_inv,← inv_pow] at h₂
    have heD : density θ = gaussianTransportDensity g (J θ g) := by dsimp only [density]; rw [hInv]
    rw [← heD] at h₂
    exact h₂
  exact ⟨(div_eq_iff hDensity.ne').2 (h₁'.trans (mul_comm _ _)),
    (div_eq_iff hDensity.ne').2 (h₂'.trans (mul_comm _ _))⟩

end DufetelleMath.MathematicalFinance
