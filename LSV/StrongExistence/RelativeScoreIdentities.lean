/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.TorusEntropy
import LSV.WeakTorusIntervalCalculus

/-! Conditional relative-score identities for two positive periodic densities. -/

open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace LSV.TorusLSVData

/-- At fixed common marginal, the difference of the full logarithmic
derivatives of the conditional moments consists of the tilted relative
score and the change of tilt, including the price derivative of the variance. -/
theorem relative_log_moment_derivative (d₁ d₂ : TorusLSVData)
    (hLy : d₁.Ly = d₂.Ly) (hq : d₁.q = d₂.q) (hv : d₁.V = d₂.V) (x : ℝ) :
    deriv d₁.M x/d₁.M x-deriv d₂.M x/d₂.M x =
      (∫ y in Icc 0 d₁.Ly, (d₁.V (x,y)*d₁.p (x,y)/d₁.r x)*(partialX d₁.p (x,y)/d₁.p (x,y)-partialX d₂.p (x,y)/d₂.p (x,y))) +
      ∫ y in Icc 0 d₁.Ly, (d₁.V (x,y)*d₁.p (x,y)/d₁.r x-d₂.V (x,y)*d₂.p (x,y)/d₂.r x)*
        (partialX d₂.p (x,y)/d₂.p (x,y)+d₂.ellX (x,y)) := by
  let k₁ := fun y => d₁.V (x,y)*d₁.p (x,y)/d₁.r x
  let k₂ := fun y => d₂.V (x,y)*d₂.p (x,y)/d₂.r x
  let μ := volume.restrict (Icc 0 d₁.Ly)
  have ck₁ : Continuous k₁ :=
    (((d₁.sV.mul d₁.sp).continuous.comp (continuous_const.prodMk continuous_id)).div_const _)
  have ck₂ : Continuous k₂ :=
    (((d₂.sV.mul d₂.sp).continuous.comp (continuous_const.prodMk continuous_id)).div_const _)
  have cfx (d : TorusLSVData) : Continuous (fun y => d.f (x,y)) :=
    d.smooth_f.continuous.comp (continuous_const.prodMk continuous_id)
  have cex (d : TorusLSVData) : Continuous (fun y => d.ellX (x,y)) :=
    d.smooth_ellX.continuous.comp (continuous_const.prodMk continuous_id)
  have hmass₁ : (∫ y, k₁ y ∂μ)=1 := by
    rw [show (∫ y, k₁ y ∂μ)=(∫ y in Icc 0 d₁.Ly, d₁.V (x,y)*d₁.p (x,y)/d₁.r x) from rfl,integral_div]
    exact div_self (d₁.r_pos x).ne'
  have hmass₂ : (∫ y, k₂ y ∂μ)=1 := by
    rw [show (∫ y, k₂ y ∂μ)=(∫ y in Icc 0 d₁.Ly, d₂.V (x,y)*d₂.p (x,y)/d₂.r x) from rfl,hLy,integral_div]
    exact div_self (d₂.r_pos x).ne'
  have he (y : ℝ) : d₁.ellX (x,y)=d₂.ellX (x,y) := by simp only [ellX,hv]
  have hi (k : ℝ → ℝ) (hk : Continuous k) (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun y => k y*f y) μ := (hk.mul hf).integrableOn_Icc
  have rel (y : ℝ) : partialX d₁.p (x,y)/d₁.p (x,y)-partialX d₂.p (x,y)/d₂.p (x,y) =
      d₁.f (x,y)-d₂.f (x,y) := by
    rw [d₁.f_formula,d₂.f_formula]
    simp only [S,hq]
    ring
  simp_rw [rel]
  rw [d₁.log_M_deriv,d₂.log_M_deriv]
  unfold m n
  simp only [mean_as_tilt]
  rw [← hLy]
  change ((∫ y, k₁ y*d₁.f (x,y) ∂μ)+(∫ y, k₁ y*d₁.ellX (x,y) ∂μ))-
      ((∫ y, k₂ y*d₂.f (x,y) ∂μ)+(∫ y, k₂ y*d₂.ellX (x,y) ∂μ)) =
    (∫ y, k₁ y*(d₁.f (x,y)-d₂.f (x,y)) ∂μ)+
      ∫ y, (k₁ y-k₂ y)*(partialX d₂.p (x,y)/d₂.p (x,y)+d₂.ellX (x,y)) ∂μ
  have hh (y : ℝ) : partialX d₂.p (x,y)/d₂.p (x,y)+d₂.ellX (x,y) =
      d₂.f (x,y)+d₂.ellX (x,y)+d₂.S x := by rw [d₂.f_formula]; ring
  simp_rw [he,hh]
  have split (y : ℝ) : k₁ y*(d₁.f (x,y)-d₂.f (x,y)) = k₁ y*d₁.f (x,y)-k₁ y*d₂.f (x,y) := mul_sub _ _ _
  simp_rw [split]
  rw [integral_sub (hi k₁ ck₁ _ (cfx d₁)) (hi k₁ ck₁ _ (cfx d₂))]
  have i₁ := hi k₁ ck₁ _ (cfx d₂)
  have i₂ := hi k₂ ck₂ _ (cfx d₂)
  have j₁ := hi k₁ ck₁ _ (cex d₂)
  have j₂ := hi k₂ ck₂ _ (cex d₂)
  have b₁ : Integrable (fun y => k₁ y*d₂.S x) μ := ck₁.integrableOn_Icc.mul_const _
  have b₂ : Integrable (fun y => k₂ y*d₂.S x) μ := ck₂.integrableOn_Icc.mul_const _
  have ep (y : ℝ) : (k₁ y-k₂ y)*(d₂.f (x,y)+d₂.ellX (x,y)+d₂.S x) =
      (k₁ y*d₂.f (x,y)-k₂ y*d₂.f (x,y))+(k₁ y*d₂.ellX (x,y)-k₂ y*d₂.ellX (x,y))+
        (k₁ y*d₂.S x-k₂ y*d₂.S x) := by ring
  simp_rw [ep]
  have i : Integrable (fun y => k₁ y*d₂.f (x,y)-k₂ y*d₂.f (x,y)) μ := i₁.sub i₂
  have j : Integrable (fun y => k₁ y*d₂.ellX (x,y)-k₂ y*d₂.ellX (x,y)) μ := j₁.sub j₂
  have b : Integrable (fun y => k₁ y*d₂.S x-k₂ y*d₂.S x) μ := b₁.sub b₂
  have ij : Integrable (fun y => (k₁ y*d₂.f (x,y)-k₂ y*d₂.f (x,y))+
      (k₁ y*d₂.ellX (x,y)-k₂ y*d₂.ellX (x,y))) μ := i.add j
  rw [integral_add ij b,integral_add i j,integral_sub i₁ i₂,integral_sub j₁ j₂,
    integral_sub b₁ b₂,integral_mul_const,integral_mul_const,hmass₁,hmass₂]
  ring

end LSV.TorusLSVData

namespace LSV.CommonMarginal

/-- The factor integration by parts in (15.31), with the weighted relative
score (D-pq'/q). The compared fibre (p) may vanish. -/
theorem relative_mixed_flux_cancellation {L : ℝ} (hL : 0 ≤ L)
    (p D q Q K : ℝ → ℝ) (hp : HasPeriodicIntervalWeakDerivative L p D)
    (hq : ∀ y, 0 < q y) (cq : Continuous q) (cQ : Continuous Q)
    (dq : ∀ y, HasDerivAt q (Q y) y) (hqper : Function.Periodic q L)
    (sK : ContDiff ℝ ∞ K) (hKper : Function.Periodic K L) :
    (∫ y in Icc 0 L, K y*(D y-p y*(Q y/q y))) =
      -(∫ y in Icc 0 L, (p y-q y)*(deriv K y+K y*(Q y/q y))) := by
  let μ := volume.restrict (Icc 0 L)
  let J := fun y => deriv K y+K y*(Q y/q y)
  have cK := sK.continuous
  have cK' := sK.continuous_deriv (by simp)
  have cqQ : Continuous (fun y => Q y/q y) := cQ.div cq (fun y => (hq y).ne')
  have cJ : Continuous J := cK'.add (cK.mul cqQ)
  have i (f g : ℝ → ℝ) (hf : Integrable f μ) (hg : Continuous g) :
      Integrable (fun y => f y*g y) μ := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) hg.continuousOn
    exact hf.mul_bdd hg.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hB)
  have h₁ := hp.2.2 K sK (by simpa using hKper 0)
  have h₂ := periodic_ibp_Icc q Q K (deriv K) L hL hqper hKper dq
    (fun y => (sK.differentiable (by simp) y).hasDerivAt) cQ cK'
  have e₂ (y : ℝ) : q y*J y = q y*deriv K y + Q y*K y := by
    dsimp [J]
    field_simp [(hq y).ne']
    <;> ring
  have qJ : (∫ y, q y*J y ∂μ) = 0 := by
    simp_rw [e₂]
    have i₁ : Integrable (fun y => q y*deriv K y) μ := (cq.mul cK').integrableOn_Icc
    have i₂ : Integrable (fun y => Q y*K y) μ := (cQ.mul cK).integrableOn_Icc
    rw [integral_add i₁ i₂,h₂,neg_add_cancel]
  have e₁ (y : ℝ) : K y*(D y-p y*(Q y/q y)) = D y*K y-p y*(K y*(Q y/q y)) := by ring
  have ep (y : ℝ) : p y*J y = p y*deriv K y+p y*(K y*(Q y/q y)) := mul_add _ _ _
  have epq (y : ℝ) : (p y-q y)*J y = p y*J y-q y*J y := sub_mul _ _ _
  change (∫ y, K y*(D y-p y*(Q y/q y)) ∂μ) = -(∫ y, (p y-q y)*J y ∂μ)
  simp_rw [e₁,epq]
  have iqJ : Integrable (fun y => q y*J y) μ := (cq.mul cJ).integrableOn_Icc
  have ipK : Integrable (fun y => p y*(K y*(Q y/q y))) μ := i _ _ hp.1 (cK.mul cqQ)
  rw [integral_sub (i _ _ hp.2.1 cK) ipK,h₁,
    integral_sub (i _ _ hp.1 cJ) iqJ,qJ,sub_zero]
  simp_rw [ep]
  rw [integral_add (i _ _ hp.1 cK') ipK]
  ring

end LSV.CommonMarginal
