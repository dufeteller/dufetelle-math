/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ActiveQuoteReconstruction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Analyticity of the Dupire conversion on compact continuously observed surfaces. -/

open Filter
open scoped Ring Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Dupire variance surface formed from continuous maturity and strike-curvature observations. -/
noncomputable def compactDupireSurface (K : C(X,ℝ)) (T Γ : E →L[ℝ] C(X,ℝ)) (u : E) : C(X,ℝ) :=
  (2 : ℝ) • T u * (K^2*Γ u)⁻¹ʳ

omit [CompactSpace X] in
private theorem isUnit_dupireDenominator (K : C(X,ℝ)) (G : C(X,ℝ))
    (hK : ∀ x, K x ≠ 0) (hG : ∀ x, G x ≠ 0) : IsUnit (K^2*G) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro x
  change (K^2) x * G x ≠ 0
  simp only [ContinuousMap.pow_apply]
  exact mul_ne_zero (pow_ne_zero _ (hK x)) (hG x)

/-- Evaluation gives the physical Dupire quotient wherever the strike and curvature are nonzero. -/
theorem compactDupireSurface_apply (K : C(X,ℝ)) (T Γ : E →L[ℝ] C(X,ℝ)) (u : E)
    (hK : ∀ x, K x ≠ 0) (hG : ∀ x, Γ u x ≠ 0) (x : X) :
    compactDupireSurface K T Γ u x = dupireVarianceFromJets (K x) (T u x) (Γ u x) := by
  let D := K^2*Γ u
  have hD : D x = K x^2 * Γ u x := by simp [D]
  have he := congrArg (fun a : C(X,ℝ) => a x) (Ring.mul_inverse_cancel D (isUnit_dupireDenominator K (Γ u) hK hG))
  have hn : D x ≠ 0 := hD ▸ (mul_ne_zero (pow_ne_zero 2 (hK x)) (hG x))
  have hI : (D⁻¹ʳ) x = 1/(D x) := (eq_div_iff hn).2 (by simpa only [ContinuousMap.mul_apply,ContinuousMap.one_apply,mul_comm] using he)
  change (2*T u x)*(D⁻¹ʳ) x = _
  simp only [hI,hD,dupireVarianceFromJets,div_eq_mul_inv,one_mul]

/-- The full variance surface is analytic in the surface norm whenever the
two jet observations are continuous linear maps and the denominator is nonzero. -/
theorem analyticAt_compactDupireSurface (K : C(X,ℝ)) (T Γ : E →L[ℝ] C(X,ℝ)) (u : E)
    (hK : ∀ x, K x ≠ 0) (hG : ∀ x, Γ u x ≠ 0) : AnalyticAt ℝ (compactDupireSurface K T Γ) u := by
  let D (z : E) := K^2*Γ z
  have hD : AnalyticAt ℝ D u := analyticAt_const.mul (Γ.analyticAt u)
  obtain ⟨d,hd⟩ := isUnit_dupireDenominator K (Γ u) hK hG
  have hI : AnalyticAt ℝ (Ring.inverse : C(X,ℝ) → C(X,ℝ)) (D u) := by
    change AnalyticAt ℝ (Ring.inverse : C(X,ℝ) → C(X,ℝ)) (K^2*Γ u)
    rw [← hd]
    exact analyticAt_inverse (𝕜 := ℝ) d
  exact ((T.analyticAt u).const_smul (c := (2 : ℝ))).mul (hI.comp hD)

/-- The Fréchet derivative in the surface norm evaluates to the pointwise
Dupire differential at every node of the compact window. -/
theorem fderiv_compactDupireSurface_apply (K : C(X,ℝ)) (T Γ : E →L[ℝ] C(X,ℝ)) (u v : E)
    (hK : ∀ x, 0 < K x) (hG : ∀ x, 0 < Γ u x) (x : X) :
    fderiv ℝ (compactDupireSurface K T Γ) u v x =
      2*T v x/(K x^2*Γ u x)-dupireVarianceFromJets (K x) (T u x) (Γ u x)*Γ v x/Γ u x := by
  let f := compactDupireSurface K T Γ
  let g (e : ℝ) := u+e • v
  have hg : HasDerivAt g v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hf := (analyticAt_compactDupireSurface K T Γ u (fun x => (hK x).ne') (fun x => (hG x).ne')).differentiableAt.hasFDerivAt
  have hg₀ : g 0 = u := by simp [g]
  have hf' : HasFDerivAt f (fderiv ℝ f u) (g 0) := hg₀.symm ▸ hf
  let ev : C(X,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hd := ev.hasFDerivAt.comp_hasDerivAt 0 (hf'.comp_hasDerivAt 0 hg)
  have hnear : ∀ᶠ e in 𝓝 (0 : ℝ), IsUnit (K^2*Γ (g e)) := by
    have hC : ContinuousAt (fun e => K^2*Γ (g e)) 0 := by fun_prop
    have hm : IsUnit (K^2*Γ (g 0)) := by
      rw [hg₀]
      exact isUnit_dupireDenominator K (Γ u) (fun x => (hK x).ne') (fun x => (hG x).ne')
    exact hC.eventually_mem (Units.isOpen.mem_nhds hm)
  have he : (fun e : ℝ => ev (f (g e))) =ᶠ[𝓝 0]
      (fun e : ℝ => dupireVarianceFromJets (K x) (T u x+e*T v x) (Γ u x+e*Γ v x)) := by
    filter_upwards [hnear] with e h
    have hΓ : ∀ y, Γ (g e) y ≠ 0 := by
      intro y hz
      have hh := (ContinuousMap.isUnit_iff_forall_ne_zero _).mp h y
      exact hh (by simp [hz])
    have he' := compactDupireSurface_apply K T Γ (g e) (fun y => (hK y).ne') hΓ x
    simpa [f,g,ev,map_add,map_smul] using he'
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_dupireVarianceFromJets (hK x) (hG x))

end DufetelleMath.MathematicalFinance
