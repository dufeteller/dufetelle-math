/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProjectedBochnerLoadMap
import DufetelleMath.MathematicalFinance.CIRHeavyRankJetBudget
import DufetelleMath.MathematicalFinance.CIRUniformBochnerFluxLoad

/-! Uniform operator bounds for physical sources on the stationary CIR pivot. -/

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirProjectedLoadBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirProjectedLoadBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W[" b "]" => (Lp (Lp ℝ ⊤ μ[b]) ⊤ τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)
local notation "Z[" b "]" => (Lp Y[b] 2 τ : Type)

/-- The physical translated flux maps at zero shift have the same
operator envelope at both stationary weights. -/
theorem norm_cirBochnerTranslatedFluxLoadMap_zero_le (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (L σ : W[heavy]) (M : ℝ≥0) (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M) :
    ‖cirBochnerTranslatedFluxLoadMap hν hr j heavy L σ 0‖ ≤
      2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M := by
  have hC : 0 ≤ cirHardyMultiplierBudget ν rate false := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  exact norm_cirBochnerTranslatedFluxLoad_zero_uniform_le hν hr j heavy L σ f M hL hσ

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "C" => ContinuousLinearMap.id ℝ V[false]-cirClosedConstantMeanLift hν hr j false
local notation "U" => (Lp V[false] 2 τ : Type)

/-- The projected heavy rank load has a common bound in terms of the
coefficient envelope and the full light Bochner energy norm. -/
theorem norm_cirFullHeavyProjectedBochnerLoadMap_le (a D c L σ : W[true]) (M : ℝ≥0) {K : ℝ}
    (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M) (ha : ‖a‖ ≤ K) (hD : ‖D‖ ≤ K) (hc : ‖c‖ ≤ K) :
    let L₀ := 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M
    ‖cirFullHeavyProjectedBochnerLoadMap hν hr j a D c L σ‖ ≤
      L₀*cirRankOneFluxCoefficientBudget ν rate*K*‖C‖ := by
  intro L₀
  let r := cirRankOneFluxCoefficientBudget ν rate
  let Q := cirHeavyRankFluxCoefficientMap hν hr j
  let I := ContinuousLinearMap.inl ℝ H[true] H[true]
  let W₀ := bochnerPair a (bochnerPair D c)
  let P := (C).compLpL 2 τ
  let F₁ := cirBochnerTranslatedFluxLoadMap hν hr j true L σ 0
  have hQ : ‖Q‖ ≤ r := norm_cirHeavyRankFluxCoefficientMap_uniform_le hν hr j
  have hR : 0 ≤ r := (norm_nonneg Q).trans hQ
  have hC : 0 ≤ cirHardyMultiplierBudget ν rate false := Real.sqrt_nonneg _
  have hK : 0 ≤ K := (norm_nonneg a).trans ha
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  have hF : ‖F₁‖ ≤ L₀ := norm_cirBochnerTranslatedFluxLoadMap_zero_le hν hr j true L σ M hL hσ
  have hW : ‖W₀‖ ≤ K := (norm_bochnerPair_top_le a (bochnerPair D c)).trans
    (max_le ha ((norm_bochnerPair_top_le D c).trans (max_le hD hc)))
  have hI : ‖I.compLpL 2 τ‖ ≤ 1 := I.norm_compLpL_le.trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (show max ‖x‖ ‖(0 : H[true])‖ ≤ 1*‖x‖ by rw [norm_zero,one_mul,max_eq_left (norm_nonneg _)]))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  let R := bochnerBilinearMixed Q W₀ (P u)
  have hB := norm_bochnerBilinearMixed_le Q hR
    (fun x y => ((Q x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ((Q.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg x))) (norm_nonneg y))) W₀ (P u)
  have hP : ‖P u‖ ≤ ‖C‖*‖u‖ := P.le_of_opNorm_le (C).norm_compLpL_le u
  have hR₀ : ‖R‖ ≤ r*K*(‖C‖*‖u‖) := hB.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hW hR) hP (norm_nonneg _) (mul_nonneg hR hK))
  change ‖F₁ ((I.compLpL 2 τ) R)‖ ≤ (L₀*r*K*‖C‖)*‖u‖
  calc
    _ ≤ L₀*‖(I.compLpL 2 τ) R‖ := F₁.le_of_opNorm_le hF _
    _ ≤ L₀*‖R‖ := mul_le_mul_of_nonneg_left (((I.compLpL 2 τ).le_of_opNorm_le hI R).trans_eq (one_mul _)) hL₀
    _ ≤ L₀*(r*K*(‖C‖*‖u‖)) := mul_le_mul_of_nonneg_left hR₀ hL₀
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
