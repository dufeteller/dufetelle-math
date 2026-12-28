/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerSpatialFormClass
import Foundations.Analysis.BochnerEnergyFormJetNorm
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import DufetelleMath.MathematicalFinance.CIREnergyFormDerivative
import Foundations.Analysis.SmoothBochnerEnergyForm
import DufetelleMath.MathematicalFinance.CIRFluxCoefficientMaps

/-! Polynomial dependence of the spatial CIR form in bounded time norm. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirSpatialJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirSpatialJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirSpatialJetCoordinateGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

noncomputable local instance cirSpatialJetFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "K" => (V →L[ℝ] H)
local notation "J" => (V →L[ℝ] V →L[ℝ] ℝ)

private noncomputable def cirSpatialJetScoreX : B →L[ℝ] K := cirFluxTestScoreCoefficientMap hν hr j heavy false
private noncomputable def cirSpatialJetScoreY : B →L[ℝ] K := cirFluxTestScoreCoefficientMap hν hr j heavy true
private noncomputable def cirSpatialJetReaction : B →L[ℝ] K :=
  ((ContinuousLinearMap.compL ℝ V H H).flip (cirClosedEnergyGraph_component ν rate μe 0)).comp
    (lpTopMultiplier μe 2)

private theorem norm_energyFluxPair_apply_le (a b : K) :
    ‖energyFluxPairCLM (U := V) («H» := H) a b‖ ≤ ‖a‖*‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg u))
  intro v
  rw [energyFluxPairCLM_apply]
  refine (norm_inner_le_norm (𝕜 := ℝ) (a u) (b v)).trans ?_
  calc
    _ ≤ (‖a‖*‖u‖)*(‖b‖*‖v‖) := mul_le_mul (a.le_opNorm u) (b.le_opNorm v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem norm_cirSpatialJetReaction_le : ‖cirSpatialJetReaction (ν := ν) (rate := rate) j heavy‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  let S := cirClosedEnergyGraph_component ν rate μe 0
  change ‖(lpTopMultiplier μe 2 q).comp S‖ ≤ 1*‖q‖
  have hS : ‖S‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 0
  calc
    _ ≤ ‖lpTopMultiplier μe 2 q‖*‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖q‖*1 := mul_le_mul (lpTopMultiplier_apply_norm_le (p := 2) q) hS (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency true in
/-- Finite derivatives of the spatial form are bounded uniformly in the
price center when its coefficient and score jets have common bounds. -/
theorem norm_iteratedDeriv_cirBochnerSpatialFormClass_uniform_le
    (P : (B × B × B) →L[ℝ] K) {b : ℝ → Lp (B × B × B) ⊤ τ} {L σ q : ℝ → Lp B ⊤ τ}
    {d : ℝ} {n : ℕ} (hb : ContDiff ℝ n b) (hL : ContDiff ℝ n L) (hσ : ContDiff ℝ n σ)
    (hq : ContDiff ℝ n q) {Kp Kb KL Kσ Kq : ℝ} (hP : ‖P‖ ≤ Kp)
    (hb' : ∀ i ≤ n, ‖iteratedDeriv i b d‖ ≤ Kb) (hL' : ∀ i ≤ n, ‖iteratedDeriv i L d‖ ≤ KL)
    (hσ' : ∀ i ≤ n, ‖iteratedDeriv i σ d‖ ≤ Kσ) (hq' : ∀ i ≤ n, ‖iteratedDeriv i q d‖ ≤ Kq) :
    let C := cirHardyMultiplierBudget ν rate false
    ‖iteratedDeriv n (fun t => cirBochnerSpatialFormClass hν hr ξ j heavy P (b t) (L t) (σ t) (q t)) d‖ ≤
      (2 : ℝ)^n*(Kp*Kb*(1+Real.sqrt (rate/ν)*C*KL)+(ξ^2/2)*(1+C*Kσ)+Kq) := by
  intro C
  let a := energyFluxPairCLM (U := V) («H» := H)
  let X := cirClosedEnergyGraph_component ν rate μe 1
  let Y := cirClosedEnergyGraph_component ν rate μe 2
  let S := cirClosedEnergyGraph_component ν rate μe 0
  let LX := cirSpatialJetScoreX hν hr j heavy
  let LY := cirSpatialJetScoreY hν hr j heavy
  let Q := cirSpatialJetReaction (ν := ν) (rate := rate) j heavy
  let G := (ξ^2/2) • Y
  have hX : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hY : ‖Y‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 2
  have hS : ‖S‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 0
  have hQ : ‖Q‖ ≤ 1 := norm_cirSpatialJetReaction_le (ν := ν) (rate := rate) j heavy
  have hLX : ‖LX‖ ≤ Real.sqrt (rate/ν)*C := norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy false
  have hLY : ‖LY‖ ≤ C := by
    change ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖ ≤ cirHardyMultiplierBudget ν rate false
    simpa only [ite_true,one_mul] using norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy true
  have hG : ‖G‖ ≤ ξ^2/2 := by
    change ‖(ξ^2/2) • Y‖ ≤ ξ^2/2
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ξ^2/2)]
    exact (mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq (mul_one _)
  have h := @norm_iteratedDeriv_bochnerEnergyFormClass_le_of_pair_bound ℝ (B × B × B) B K J _ τ _ _ _ _ _ _ _ _
    a 1 zero_le_one (fun u v => by simpa only [one_mul] using norm_energyFluxPair_apply_le (ν := ν) (rate := rate) j heavy u v)
    P LX LY Q X Y G S b L σ q d n hb hL hσ hq Kb KL Kσ Kq hb' hL' hσ' hq'
  have hKb := (norm_nonneg _).trans (hb' 0 (Nat.zero_le n))
  have hKL := (norm_nonneg _).trans (hL' 0 (Nat.zero_le n))
  have hKσ := (norm_nonneg _).trans (hσ' 0 (Nat.zero_le n))
  have hKq := (norm_nonneg _).trans (hq' 0 (Nat.zero_le n))
  have hKp := (norm_nonneg P).trans hP
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine h.trans ?_
  calc
    _ ≤ 1*(2 : ℝ)^n*(Kp*Kb)*(1+Real.sqrt (rate/ν)*C*KL) +
        1*(2 : ℝ)^n*(ξ^2/2)*(1+C*Kσ) + 1*(2 : ℝ)^n*(1*Kq)*1 := by gcongr
    _ = _ := by ring

end

end DufetelleMath.MathematicalFinance
