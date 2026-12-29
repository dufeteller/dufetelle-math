/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOrbitFamily

/-! Linear dependence of an operator on a parameter when only the individual time orbits are strongly measurable. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

variable {α X E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem norm_lpOrbitFamily_le (A : α → E →L[ℝ] F)
    (hA : ∀ x, AEStronglyMeasurable (fun t => A t x) μ) {C : ℝ}
    (hc : 0 ≤ C) (hC : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) :
    ‖lpOrbitFamily (p := p) A hA C hC‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [lpOrbitFamily_ae A hA C hC u,hC] with t he ht
  rw [he]
  exact (A t).le_of_opNorm_le ht (u t)

theorem exists_lpOrbitParameter (A : X → α → E →L[ℝ] F)
    (hadd : ∀ x y t u, A (x + y) t u = A x t u + A y t u)
    (hmul : ∀ (r : ℝ) x t u, A (r • x) t u = r • A x t u)
    (hA : ∀ x u, AEStronglyMeasurable (fun t => A x t u) μ) {C : ℝ}
    (hc : 0 ≤ C) (hC : ∀ x t, ‖A x t‖ ≤ C * ‖x‖) :
    ∃ B : X →L[ℝ] Lp E p μ →L[ℝ] Lp F p μ, ‖B‖ ≤ C ∧
      ∀ x u, B x u =ᵐ[μ] fun t => A x t (u t) := by
  let L (x : X) := lpOrbitFamily (p := p) (A x) (hA x) (C * ‖x‖) (ae_of_all μ (hC x))
  have hl (x : X) (u : Lp E p μ) : L x u =ᵐ[μ] fun t => A x t (u t) :=
    lpOrbitFamily_ae _ _ _ _ _
  let M : X →ₗ[ℝ] Lp E p μ →L[ℝ] Lp F p μ :=
    { toFun := L
      map_add' := fun x y => by
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        filter_upwards [hl (x+y) u,hl x u,hl y u,Lp.coeFn_add (L x u) (L y u)] with t h₁ h₂ h₃ h₄
        change L (x+y) u t = (L x u + L y u : Lp F p μ) t
        rw [h₁,h₄,Pi.add_apply,h₂,h₃,hadd]
      map_smul' := fun r x => by
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        filter_upwards [hl (r • x) u,hl x u,Lp.coeFn_smul r (L x u)] with t h₁ h₂ h₃
        change L (r • x) u t = (r • L x u : Lp F p μ) t
        rw [h₁,h₃,Pi.smul_apply,h₂,hmul] }
  have hb (x : X) : ‖M x‖ ≤ C * ‖x‖ :=
    norm_lpOrbitFamily_le (A x) (hA x) (mul_nonneg hc (norm_nonneg _)) (ae_of_all μ (hC x))
  exact ⟨M.mkContinuous C hb,M.mkContinuous_norm_le hc hb,hl⟩

end DufetelleMath.Analysis
