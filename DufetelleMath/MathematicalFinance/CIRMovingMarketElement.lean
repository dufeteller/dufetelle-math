/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRelativeEmbedding

/-! Realization of a continuous price jet in the underlying scalar market space. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Z Ω W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {D : PointwiseBanachAlgebraData Z Ω}
  {m : W → Ω → ℝ} {a : Ω → ℝ} {C K : ℝ}

theorem HasCIRMarketEmbedding.relativeBase (h : HasCIRMarketEmbedding D m C)
    (u : Z) (hu : ‖u‖ ≤ K) (he : ∀ t, D.eval u t = (a t)⁻¹) :
    HasCIRMarketEmbedding D (fun w t => m w t / a t) (((D.bound : ℝ)*K)*C) := by
  refine h.relative ⟨u⟩ ?_ he
  rw [PointwiseBanachAlgebra.norm_def]
  exact mul_le_mul_of_nonneg_left hu D.bound.coe_nonneg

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

def HasCIRMovingMarketElement (u : J) (b : ℝ) : Prop :=
  ∃ z : U, ‖z‖ ≤ cirMarketJetBudget T s*b ∧
    ∀ tx : Θ × ℝ, scalarPriceRepresentative hT hs z tx.1 tx.2 = u 0 tx.1 tx.2

theorem cirMovingMarketElement (u : J) {b : ℝ} (hb : 0 ≤ b) (hu : ∀ i, ‖u i‖ ≤ b)
    (hd : ∀ (t : Θ) (i : Fin (s+1)) x,
      HasDerivAt (fun y => u i.castSucc t y) (u i.succ t x) x) :
    HasCIRMovingMarketElement hT hs u b := by
  have ho := exists_cirUniformScalarPriceTimeSpace_of_smooth hT s u hb hu hd
  refine ⟨ho.choose,ho.choose_spec.1.trans_eq ?_,fun tx => ?_⟩
  · unfold cirMarketJetBudget
    rw [max_mul_of_nonneg _ _ hb, mul_assoc (s+2 : ℝ), mul_assoc (Real.sqrt T)]
  · exact congrFun (scalarPriceRepresentative_eq_of_ae hT hs ho.choose tx.1 (u 0 tx.1).continuous
      (ho.choose_spec.2 0 tx.1 0).symm) tx.2

end DufetelleMath.MathematicalFinance
