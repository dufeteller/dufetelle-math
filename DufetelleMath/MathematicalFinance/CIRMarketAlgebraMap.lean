/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarSmoothMarket
import DufetelleMath.MathematicalFinance.CIRScalarPriceTimeAlgebra
import Foundations.Analysis.WeakMarketJets

/-! Bounded linear realization of continuous price jets in the scalar market algebra. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B" => BoundedContinuousFunction ℝ ℝ
local notation "J" => (Fin (s+2) → C(Θ,B))

private theorem liftMarketEval {W Z Ω : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : PointwiseBanachAlgebraData Z Ω)
    (m : W → Ω → ℝ) (hm : ∀ a b : ℝ, ∀ w v t, m (a • w + b • v) t = a * m w t + b * m v t)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ w, ∃ z : Z, ‖z‖ ≤ C*‖w‖ ∧ ∀ t, D.eval z t = m w t) :
    ∃ L : W →L[ℝ] PointwiseBanachAlgebra D, ‖L‖ ≤ (D.bound : ℝ)*C ∧
      ∀ w t, PointwiseBanachAlgebra.evalAlgHom t (L w) = m w t := by
  let R (w : W) (z : PointwiseBanachAlgebra D) :=
    ∀ t, PointwiseBanachAlgebra.evalAlgHom t z = m w t
  have he : RespectsLinearCombinations R := by
    intro w w' z z' v hw hw' a b hv
    apply PointwiseBanachAlgebra.ext_eval
    intro t
    rw [hv t,hm,map_add,map_smul,map_smul,hw t,hw' t,smul_eq_mul,smul_eq_mul]
  refine exists_continuousLinearMap_of_relation he (mul_nonneg D.bound.coe_nonneg hc) (fun w => ?_)
  obtain ⟨z,hz,ez⟩ := h w
  refine ⟨⟨z⟩,?_,ez⟩
  rw [PointwiseBanachAlgebra.norm_def,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz D.bound.coe_nonneg

noncomputable def cirMarketJetBudget (T : ℝ) (s : ℕ) : ℝ :=
  let c := Real.sqrt cirUniformScalarPriceMass.toReal
  max c ((s+2 : ℝ)*(Real.sqrt T*c))

noncomputable def cirMarketAlgebraBudget (T : ℝ) (s : ℕ) : ℝ :=
  max 1 (cirUniformScalarPriceProductBudget s) * cirMarketJetBudget T s

theorem cirMarketJetBudget_nonneg (T : ℝ) (s : ℕ) : 0 ≤ cirMarketJetBudget T s :=
  (Real.sqrt_nonneg _).trans (le_max_left _ _)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule

private theorem realizeMarketJet (u : J) {b : ℝ} (hb : 0 ≤ b) (hu : ∀ i, ‖u i‖ ≤ b)
    (hd : ∀ (t : Θ) (i : Fin (s+1)) x,
      HasDerivAt (fun y => u i.castSucc t y) (u i.succ t x) x) :
    ∃ z : cirUniformScalarPriceTimeSpace hT s, ‖z‖ ≤ cirMarketJetBudget T s*b ∧
      ∀ tx : Θ × ℝ, scalarPriceRepresentative hT hs z tx.1 tx.2 = u 0 tx.1 tx.2 := by
  have ho := exists_cirUniformScalarPriceTimeSpace_of_smooth hT s u hb hu hd
  refine ⟨ho.choose,ho.choose_spec.1.trans_eq ?_,fun tx => ?_⟩
  · unfold cirMarketJetBudget
    rw [max_mul_of_nonneg _ _ hb, mul_assoc (s+2 : ℝ), mul_assoc (Real.sqrt T)]
  · exact congrFun (scalarPriceRepresentative_eq_of_ae hT hs ho.choose tx.1 (u 0 tx.1).continuous
      (ho.choose_spec.2 0 tx.1 0).symm) tx.2

/-- A linear realization into the algebra with exact market values. -/
def HasCIRMarketEmbedding {Z Ω W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (D : PointwiseBanachAlgebraData Z Ω)
    (m : W → Ω → ℝ) (K : ℝ) : Prop :=
  ∃ L : W →L[ℝ] PointwiseBanachAlgebra D, ‖L‖ ≤ K ∧
    ∀ w t, PointwiseBanachAlgebra.evalAlgHom t (L w) = m w t

local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "G" => scalarUniformGroup hT (s := s)
local notation "N" => scalarUniformNormedSpace hT (s := s)
local notation "D₀" => @cirScalarPriceTimeAlgebraData T hT s hs

def HasCIRMarketAlgebraMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : W → Θ × ℝ → ℝ) : Prop :=
  @HasCIRMarketEmbedding U (Θ × ℝ) W G N _ _ D₀ m (cirMarketAlgebraBudget T s)

/-- Linear dependence on any normed market domain whose derivatives through
order s+1 have bounded continuous representatives controlled by its norm. -/
theorem exists_cirMarketAlgebraMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : W →L[ℝ] J) (hm : ∀ w i, ‖M w i‖ ≤ ‖w‖)
    (hd : ∀ w (t : Θ) (i : Fin (s+1)) x,
      HasDerivAt (fun y => M w i.castSucc t y) (M w i.succ t x) x) :
    HasCIRMarketAlgebraMap hT hs (fun w tx => M w 0 tx.1 tx.2) := by
  refine @liftMarketEval W U (Θ × ℝ) _ _ G N D₀ (fun w tx => M w 0 tx.1 tx.2) ?_
    (cirMarketJetBudget T s) (cirMarketJetBudget_nonneg T s) ?_
  · intro a b w v t
    rw [map_add,map_smul,map_smul]
    rfl
  · exact fun w => realizeMarketJet hT hs (M w) (norm_nonneg w) (hm w) (hd w)

end DufetelleMath.MathematicalFinance
