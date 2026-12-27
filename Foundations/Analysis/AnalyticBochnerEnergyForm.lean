/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerEnergyFormClass
import Mathlib.Analysis.Analytic.Linear

/-! Analyticity of the bounded form built from the two energy fluxes and reaction. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {α R S X Y P : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The product-valued field retains analytic parameter dependence in the
same Bochner norm as its component paths. -/
theorem analyticAt_bochnerPair {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : P → Lp X p μ} {v : P → Lp Y p μ} {d : P}
    (hu : AnalyticAt ℝ u d) (hv : AnalyticAt ℝ v d) :
    AnalyticAt ℝ (fun t => bochnerPair (u t) (v t)) d := by
  let I := (ContinuousLinearMap.inl ℝ X Y).compLpL p μ
  let J := (ContinuousLinearMap.inr ℝ X Y).compLpL p μ
  exact ((I.analyticAt (u d)).comp hu).add ((J.analyticAt (v d)).comp hv)

/-- Analytic bounded coefficient fields give an analytic spatial form
in its operator-valued bounded Bochner norm. -/
theorem analyticAt_bochnerEnergyFormClass
    (pair : X →L[ℝ] X →L[ℝ] Y) (F : R →L[ℝ] X)
    (L M Q : S →L[ℝ] X) (x₀ y₀ g₀ s₀ : X)
    {b : P → Lp R ⊤ μ} {ℓ σ q : P → Lp S ⊤ μ} {d : P}
    (hb : AnalyticAt ℝ b d) (hℓ : AnalyticAt ℝ ℓ d) (hσ : AnalyticAt ℝ σ d)
    (hq : AnalyticAt ℝ q d) :
    AnalyticAt ℝ (fun t => bochnerEnergyFormClass pair F L M Q x₀ y₀ g₀ s₀ (b t) (ℓ t) (σ t) (q t)) d := by
  let ℒ := L.compLpL ⊤ μ
  let ℳ := M.compLpL ⊤ μ
  let ℱ := F.compLpL ⊤ μ
  let Rlift := Q.compLpL ⊤ μ
  let Φ := lpTopBilinear (μ := μ) pair
  let x (t : P) := boundedBochnerConstant μ x₀+ℒ (ℓ t)
  let y (t : P) := boundedBochnerConstant μ y₀+ℳ (σ t)
  let g := boundedBochnerConstant μ g₀
  let s := boundedBochnerConstant μ s₀
  have hx : AnalyticAt ℝ x d := analyticAt_const.add ((ℒ.analyticAt (ℓ d)).comp hℓ)
  have hy : AnalyticAt ℝ y d := analyticAt_const.add ((ℳ.analyticAt (σ d)).comp hσ)
  have hF : AnalyticAt ℝ (fun t => ℱ (b t)) d := (ℱ.analyticAt (b d)).comp hb
  have hQ : AnalyticAt ℝ (fun t => Rlift (q t)) d := (Rlift.analyticAt (q d)).comp hq
  have hg : AnalyticAt ℝ (fun _ : P => g) d := analyticAt_const
  have hs : AnalyticAt ℝ (fun _ : P => s) d := analyticAt_const
  have hA := (Φ.analyticAt_bilinear (ℱ (b d),x d)).comp₂ hF hx
  have hB := (Φ.analyticAt_bilinear (g,y d)).comp₂ hg hy
  have hC := (Φ.analyticAt_bilinear (Rlift (q d),s)).comp₂ hQ hs
  exact (hA.add hB).add hC

end DufetelleMath.Analysis
