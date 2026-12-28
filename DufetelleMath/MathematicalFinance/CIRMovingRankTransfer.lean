/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFeedbackPath
import DufetelleMath.MathematicalFinance.CIRMovingHeavyCombined

/-! Transport of the two rank corrections from the light trial field
to the horizontal current in either target weight. -/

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
local notation "Q" => cirMovingRankObservation hν hr j false α ha
local notation "R" => cirMovingStateRank hν hr j heavy d α ha hb false

noncomputable def cirMovingRankTransfer : V₀ →L[ℝ] H :=
  (s.halfMap μ).comp (((L).comp Q).comp X) + (R).comp S

noncomputable def cirMovingRankTransferBudget (a₁ B : ℝ) :=
  a₁/2 * cirMovingRankSectionBound hν hr heavy false +
    cirMovingStateRankBudget hν hr heavy B

theorem norm_cirMovingRankTransfer_le :
    ‖cirMovingRankTransfer hν hr j heavy s d α ha hb‖ ≤
      cirMovingRankTransferBudget hν hr heavy a₁ B := by
  have hx : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hs : ‖S‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 0
  have hu : ‖s.halfMap μ‖ ≤ a₁/2 := by
    exact norm_boundedRealLpMultiplier_le s.measurable_half
      (div_nonneg s.upper_pos.le (by norm_num)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact s.half_bound z.1)
  have hQ := norm_cirMovingRankObservation_le hν hr j false α ha
  have hL := (norm_cirMovingRankSections_le hν hr j heavy α ha hb).2
  have hj := cirMovingComp_norm_le hu (cirMovingComp_norm_le (cirMovingComp_norm_le hL hQ) hx)
  have hk := cirMovingComp_norm_le (norm_cirMovingStateRank_le hν hr j heavy d α ha hb false) hs
  rw [mul_one,mul_one] at hj
  rw [mul_one] at hk
  exact (norm_add_le _ _).trans (add_le_add hj hk)

section Time
variable {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
  {surface : ι → CIRMovingSurfaceAt a₀ a₁ r} {drift : ι → CIRMovingDriftAt B}
  {tilt : ι → ℝ} (hn : ∀ t, 0 ≤ tilt t) (hm : ∀ t, tilt t ≤ rate/4)

theorem continuous_cirMovingRankTransfer_apply
    (h : HasCIRMovingPricePath surface drift) (ht : Continuous tilt) (u : V₀) :
    Continuous (fun t => cirMovingRankTransfer hν hr j heavy (surface t) (drift t)
      (tilt t) (hn t) (hm t) u) := by
  have hJ := continuous_cirMovingRankFlux_between hν hr j heavy false hn hm ht
  have hF := continuous_cirMovingHalfMap_apply μ h (hJ.clm_apply (continuous_const (y := X u)))
  have hR := continuous_cirMovingStateRank_apply hν hr j heavy false hn hm h ht
    (continuous_const (y := S u))
  exact hF.add hR
end Time

end DufetelleMath.MathematicalFinance
