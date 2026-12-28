/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRank
import DufetelleMath.MathematicalFinance.CIRMovingRankLoad

/-! Bounded contribution of an untilted field to the variational
loads at both moving weights. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

open private testPair testPair_bound continuous_testPair from DufetelleMath.MathematicalFinance.CIRMovingRankLoad

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℝ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (d : CIRMovingDriftAt B) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "U" => cirMovingPriceCorrection hν hr j heavy d
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "C" => cirHardyMultiplierBudget ν rate false

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "F" => cirMovingPhysicalRank hν hr j heavy s d α hb

noncomputable def cirMovingPhysicalRankLoad : V₀ →L[ℝ] V →L[ℝ] ℝ := (testPair (X+U)).comp F

theorem cirMovingPhysicalRankLoad_apply (u : V₀) (v : V) :
    cirMovingPhysicalRankLoad hν hr j heavy s d α hb u v = inner ℝ (F u) (X v + U v) := rfl

include ha in
theorem norm_cirMovingPhysicalRankLoad_le :
    ‖cirMovingPhysicalRankLoad hν hr j heavy s d α hb‖ ≤
      cirMovingRankLoadBudget hν hr heavy a₁ B :=
  cirMovingComp_norm_le (testPair_bound (norm_cirMovingHorizontalTest_le hν hr j heavy d))
    (norm_cirMovingPhysicalRank_le hν hr j heavy s d α ha hb)

section Time
variable {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
  {surface : ι → CIRMovingSurfaceAt a₀ a₁ r} {drift : ι → CIRMovingDriftAt B}
  {tilt : ι → ℝ} (hn : ∀ t, 0 ≤ tilt t) (hm : ∀ t, tilt t ≤ rate/4)

theorem continuous_cirMovingPhysicalRankLoad_apply (h : HasCIRMovingPricePath surface drift)
    (t₀ : ι) (ht : Continuous tilt) (u : V₀) :
    Continuous (fun t => cirMovingPhysicalRankLoad hν hr j heavy (surface t) (drift t)
      (tilt t) (hm t) u) :=
  continuous_testPair ((continuous_const (y := X)).add
    (continuous_cirMovingPriceCorrection hν hr j heavy h t₀))
    (continuous_cirMovingPhysicalRank_apply hν hr j heavy hm h ht u)
end Time

end DufetelleMath.MathematicalFinance
