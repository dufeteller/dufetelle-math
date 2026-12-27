/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FixedMarkedPrice

/-! Adjoints and common Cauchy bounds for a local representation by marked propagation. -/

open Filter Metric
open scoped NNReal Topology
set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Step" => ((D → H →L[ℝ] H) × (H →L[ℝ] H))

/-- The measured price is locally the terminal payoff. Its derivative is the
market component of the marked adjoint, and one radius and bound work for
every perturbation in the closed half-ball. -/
def IsLocalMarkedPriceAt (d : D) (steps : List Step) (e : H)
    (payoff : H →L[ℝ] ℝ) (f : D → ℝ) : Prop :=
  let adj := markedPropagationAdjoint d payoff steps e
  (∀ᶠ p in 𝓝 d, f p = payoff (markedLinearPropagation steps p e)) ∧
    AnalyticAt ℝ f d ∧ HasFDerivAt f adj.2 d ∧
    ∃ r : ℝ≥0, ∃ P : ℝ, 0 < r ∧ 0 ≤ P ∧ HasAnalyticPriceDiscs f d r P ∧
      ∀ v : D, ‖v‖ ≤ (r : ℝ)/2 →
        |f (d+v) - f d - adj.2 v| ≤ 2*P*‖v‖^2/(r : ℝ)^2

theorem HasMarkedAdjointAt.localPrice {d : D} {steps : List Step} {e : H}
    {payoff : H →L[ℝ] ℝ} {f : D → ℝ}
    (h : HasMarkedAdjointAt d steps (fun _ => e) payoff)
    (he : ∀ᶠ p in 𝓝 d, f p = payoff (markedLinearPropagation steps p e)) :
    IsLocalMarkedPriceAt d steps e payoff f := by
  let g (p : D) := payoff (markedLinearPropagation steps p e)
  have hg : IsFixedMarkedPriceAt d steps e payoff g := h.fixed (fun _ => rfl)
  have heq : f =ᶠ[𝓝 d] g := he
  have ha := hg.2.1.congr heq.symm
  have hd := hg.2.2.1.congr_of_eventuallyEq heq
  obtain ⟨r,P,hr,hP,hdisc⟩ := exists_analyticPriceDiscs ha
  refine ⟨he,ha,hd,r,P,hr,hP,hdisc,fun v hv => ?_⟩
  have hb := hdisc.remainder hr hP hv
  rw [hd.fderiv] at hb
  exact hb

end DufetelleMath.Analysis
