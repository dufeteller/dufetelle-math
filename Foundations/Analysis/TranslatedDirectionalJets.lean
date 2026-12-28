/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Transfer of higher directional derivatives under a local translation. -/

open Filter
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

private theorem fderiv_translate_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : E → F} {x c : E} (hX : DifferentiableAt ℝ X (c+x)) (v : E) :
    fderiv ℝ (fun y => X (c+y)) x v = fderiv ℝ X (c+x) v := by
  have hL : HasFDerivAt (fun z : E => c+z) (ContinuousLinearMap.id ℝ E) x := by
    change HasFDerivAt ((fun _ : E => c)+id) (ContinuousLinearMap.id ℝ E) x
    simpa only [zero_add] using (hasFDerivAt_const c x).add (hasFDerivAt_id x)
  have h := hX.hasFDerivAt.comp x hL
  exact congrArg (fun L : E →L[ℝ] F => L v) h.fderiv

/-- Local agreement after translating a control line transfers all
ordered partial derivatives through order three. -/
theorem directional_jets_eq_of_eventuallyEq_translate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : E → F} {x c : E} (hX : ContDiff ℝ 3 X) (h : (fun z => X (c+z)) =ᶠ[𝓝 x] Y) :
    let D := fun v (H : E → F) z => fderiv ℝ H z v
    X (c+x) = Y x ∧
    (∀ u, D u X (c+x) = D u Y x) ∧
    (∀ u v, D v (D u X) (c+x) = D v (D u Y) x) ∧
    (∀ u v w, D w (D v (D u X)) (c+x) = D w (D v (D u Y)) x) := by
  intro D
  let shift := fun (G : E → F) z => G (c+z)
  have hc₁ (u : E) : ContDiff ℝ 2 (D u X) :=
    (hX.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hc₂ (u v : E) : ContDiff ℝ 1 (D v (D u X)) :=
    ((hc₁ u).contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hDeriv {G : E → F} (hG : Differentiable ℝ G) (v : E) : D v (shift G) = shift (D v G) :=
    funext (fun y => fderiv_translate_apply (hG (c+y)) v)
  have hCongr {G H : E → F} (h : G =ᶠ[𝓝 x] H) (v : E) : D v G =ᶠ[𝓝 x] D v H :=
    (h.fderiv (𝕜 := ℝ)).mono (fun _ he => congrArg (fun L : E →L[ℝ] F => L v) he)
  have h₁ (u : E) : shift (D u X) =ᶠ[𝓝 x] D u Y := by
    rw [← hDeriv (hX.differentiable (by norm_num))]
    exact hCongr h u
  have h₂ (u v : E) : shift (D v (D u X)) =ᶠ[𝓝 x] D v (D u Y) := by
    rw [← hDeriv ((hc₁ u).differentiable (by norm_num))]
    exact hCongr (h₁ u) v
  have h₃ (u v w : E) : shift (D w (D v (D u X))) =ᶠ[𝓝 x] D w (D v (D u Y)) := by
    rw [← hDeriv ((hc₂ u v).differentiable (by norm_num))]
    exact hCongr (h₂ u v) w
  exact ⟨h.eq_of_nhds,fun u => (h₁ u).eq_of_nhds,fun u v => (h₂ u v).eq_of_nhds,
    fun u v w => (h₃ u v w).eq_of_nhds⟩

end DufetelleMath.Analysis
