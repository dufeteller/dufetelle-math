/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketElement

/-! Additive weak perturbations with exact relative scalar values. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B" => BoundedContinuousFunction ℝ ℝ
local notation "J" => (Fin (s+2) → C(Θ,B))
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "G" => scalarUniformGroup hT (s := s)
local notation "N" => scalarUniformNormedSpace hT (s := s)
local notation "D₀" => @cirScalarPriceTimeAlgebraData T hT s hs

/-- The parameter is an additive increment v. Its scalar realization has
value v divided by the positive reference price variance. -/
def HasCIRMovingMarketEmbedding (a : Θ → ℝ → ℝ) (K : ℝ) : Prop :=
  @HasCIRMarketEmbedding U (Θ × ℝ) (CIRWeakMarket T s) G N _ _ D₀
    (fun v tx => cirWeakMarketValue v tx / a tx.1 tx.2) K

theorem cirMovingMarketEmbedding_of_jet (a : Θ → ℝ → ℝ)
    (u : J) {b : ℝ} (hb : 0 ≤ b) (hu : ∀ i, ‖u i‖ ≤ b)
    (he : ∀ t x, u 0 t x = (a t x)⁻¹)
    (hd : ∀ (t : Θ) (i : Fin (s+1)) x,
      HasDerivAt (fun y => u i.castSucc t y) (u i.succ t x) x) :
    HasCIRMovingMarketEmbedding hT hs a ((cirMarketAlgebraBudget T s*b)*cirMarketAlgebraBudget T s) := by
  obtain ⟨z,hz,ez⟩ := cirMovingMarketElement hT hs u hb hu hd
  rw [show cirMarketAlgebraBudget T s*b =
    max 1 (cirUniformScalarPriceProductBudget s)*(cirMarketJetBudget T s*b) from mul_assoc _ _ _]
  exact @HasCIRMarketEmbedding.relativeBase U (Θ × ℝ) (CIRWeakMarket T s) G N _ _
    D₀ (@cirWeakMarketValue T s) (fun tx => a tx.1 tx.2) (cirMarketAlgebraBudget T s)
    (cirMarketJetBudget T s*b) (cirWeakMarket_algebraMap hT hs)
    z hz (fun tx => (ez tx).trans (he tx.1 tx.2))

end DufetelleMath.MathematicalFinance
