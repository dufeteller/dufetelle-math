/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFeedbackPath
import DufetelleMath.MathematicalFinance.CIRMovingRankTransfer

/-! Rank correction from an untilted input, with a tilt only on the
output side. It applies in particular to the factor-constant marginal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℝ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ₀ 1
local notation "L" => cirMovingRankSection hν hr j heavy α (by linarith)
local notation "Q" => cirMovingRankObservation hν hr j false 0 le_rfl
local notation "R" => (cirMovingStateRankLift hν hr j heavy d α hb).comp (cirMovingStateMoment hν hr j false 0 le_rfl)

noncomputable def cirMovingPhysicalRank : V₀ →L[ℝ] H :=
  (s.halfMap μ).comp (((L).comp Q).comp X) + (R).comp S

include ha in
theorem norm_cirMovingPhysicalRank_le :
    ‖cirMovingPhysicalRank hν hr j heavy s d α hb‖ ≤
      cirMovingRankTransferBudget hν hr heavy a₁ B := by
  have hx : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hs : ‖S‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 0
  have hu : ‖s.halfMap μ‖ ≤ a₁/2 := by
    exact norm_boundedRealLpMultiplier_le s.measurable_half
      (div_nonneg s.upper_pos.le (by norm_num)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact s.half_bound z.1)
  have hQ := norm_cirMovingRankObservation_le hν hr j false 0 le_rfl
  have hL := (norm_cirMovingRankSections_le hν hr j heavy α ha hb).2
  have hj := cirMovingComp_norm_le hu (cirMovingComp_norm_le (cirMovingComp_norm_le hL hQ) hx)
  have hi := (norm_cirMovingRankSections_le hν hr j heavy α ha hb).1
  have hp := cirMovingComp_norm_le (norm_cirMovingPriceMap_le μ
    (measurable_const.mul (d.smooth_c.continuous.measurable)) (d.rank_inverse_bound hν)) hi
  have hq := cirMovingComp_norm_le (norm_cirMovingPriceMap_le μ
    (d.smooth_D.continuous.measurable.sub (measurable_const.mul d.smooth_c.continuous.measurable))
    (d.rank_direct_bound hν)) hL
  have hR : ‖R‖ ≤ cirMovingStateRankBudget hν hr heavy B :=
    cirMovingComp_norm_le ((norm_add_le _ _).trans (add_le_add hp hq))
      (norm_cirMovingStateMoment_le hν hr j false 0 le_rfl)
  have hk := cirMovingComp_norm_le hR hs
  rw [mul_one,mul_one] at hj
  rw [mul_one] at hk
  exact (norm_add_le _ _).trans (add_le_add hj hk)

section Time
variable {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
  {surface : ι → CIRMovingSurfaceAt a₀ a₁ r} {drift : ι → CIRMovingDriftAt B}
  {tilt : ι → ℝ} (hn : ∀ t, 0 ≤ tilt t) (hm : ∀ t, tilt t ≤ rate/4)

theorem continuous_cirMovingPhysicalRank_apply
    (h : HasCIRMovingPricePath surface drift) (ht : Continuous tilt) (u : V₀) :
    Continuous (fun t => cirMovingPhysicalRank hν hr j heavy (surface t) (drift t)
      (tilt t) (hm t) u) := by
  have hJ := continuous_cirMovingRankSection hν hr j heavy hm ht
  have hF := continuous_cirMovingHalfMap_apply μ h
    (hJ.clm_apply (continuous_const (y := Q (X u))))
  have hR := continuous_cirMovingStateRankLift_apply hν hr j heavy hm h ht
    (continuous_const (y := cirMovingStateMoment hν hr j false 0 le_rfl (S u)))
  exact hF.add hR
end Time

theorem cirMovingPhysicalRank_zero (u : V₀) :
    cirMovingPhysicalRank hν hr j heavy s d 0 (by linarith) u =
      cirMovingRankTransfer hν hr j heavy s d 0 le_rfl (by linarith) u := rfl

end DufetelleMath.MathematicalFinance
