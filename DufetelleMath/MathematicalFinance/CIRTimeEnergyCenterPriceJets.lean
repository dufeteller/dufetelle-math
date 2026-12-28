/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenterPriceStateCommutation
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterTransport
import DufetelleMath.MathematicalFinance.CIRTimeGraphTranslationGroup
import Foundations.Analysis.ObservedOrbitJetIntertwining

/-! Compatibility of all physical price jets after changing localization center. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenterPriceEnergyJetGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenterPriceEnergyJetSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j k : ℤ) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) heavy
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ[i] 0
local notation "J[" i "]" => hilbertPivotMass S[i]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G[" i "]" => (zeroTraceTimeGraph (μ := τ) J[i] 0 : Type)
local notation "E[" i "]" => zeroTraceTimeEnergyEmbedding hT S[i]
local notation "H[" i "]" => cirZeroTracePriceShift (T := T) hν hr (i : ℝ) heavy
local notation "P[" i "]" => fun d => cirClosedEnergyGraph_priceShift ν₀ hr (i : ℝ) d heavy
local notation "Z" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k heavy
local notation "M" => cirTimeEnergy_changeCenter ν₀ hr hT heavy j k
local notation "Q" => cirClosedEnergyGraph_changeCenter ν₀ hr (j : ℝ) (k : ℝ) heavy

/-- The state and continuous trace take the same values when translated
before or after the band change. -/
theorem cirTimeEnergy_changeCenter_priceShift (g : G[j]) (d : ℝ) :
    M (E[j] (H[j] d g)) = E[k] (H[k] d (Z g)) := by
  apply timeContinuousImageGraph_eq_of_energy_initial hT S[k]
  · change (Q).compLpL 2 τ ((P[j] d).compLpL 2 τ g.val.1) =
      (P[k] d).compLpL 2 τ ((Q).compLpL 2 τ g.val.1)
    have h := cirClosedEnergyGraph_changeCenter_comp_priceShift ν₀ hr (j : ℝ) (k : ℝ) d heavy
    have he := (compLpL_comp (p := 2) (μ := τ) Q (P[j] d)).symm.trans
      ((congrArg (fun L => L.compLpL 2 τ) h).trans (compLpL_comp (p := 2) (μ := τ) (P[k] d) Q))
    exact DFunLike.congr_fun he g.val.1
  · let t₀ : Icc (0 : ℝ) T := ⟨0,left_mem_Icc.mpr hT⟩
    let L := cirEnergyPivot_changeCenter ν₀ hr heavy j k
    change L (zeroTracePivotTrace hT S[j] (H[j] d g) t₀) =
      zeroTracePivotTrace hT S[k] (H[k] d (Z g)) t₀
    have h₀ := (zeroTracePivotTrace_spec hT S[j] (H[j] d g)).1
    have h₁ := (zeroTracePivotTrace_spec hT S[k] (H[k] d (Z g))).1
    exact (congrArg (fun x => L x) h₀).trans ((map_zero L).trans h₁.symm)

/-- Each weak price jet of a compatible smooth zero-trace orbit carries
compatible Bochner states and continuous traces at the two centers. -/
theorem cirTimeEnergy_changeCenter_priceJet (g : G[j]) {n : ℕ}
    (h₀ : ContDiff ℝ n (fun d => H[j] d g)) (h₁ : ContDiff ℝ n (fun d => H[k] d (Z g))) :
    M (E[j] (iteratedDeriv n (fun d => H[j] d g) 0)) =
      E[k] (iteratedDeriv n (fun d => H[k] d (Z g)) 0) := by
  let C := timeContinuousImageGraph hT S[k]
  let A : G[j] →L[ℝ] (C : Type) := (M).comp E[j]
  let B : G[k] →L[ℝ] (C : Type) := E[k]
  have he (d : ℝ) : A (H[j] d g) = B (H[k] d (Z g)) :=
    cirTimeEnergy_changeCenter_priceShift hν hr hT j k heavy g d
  change A (iteratedDeriv n (fun d => H[j] d g) 0) = B (iteratedDeriv n (fun d => H[k] d (Z g)) 0)
  exact @observed_iteratedDeriv_eq G[j] G[k] (C : Type)
    (zeroTraceTimeGraph (μ := τ) J[j] 0).normedAddCommGroup (zeroTraceTimeGraph (μ := τ) J[j] 0).normedSpace
    (zeroTraceTimeGraph (μ := τ) J[k] 0).normedAddCommGroup (zeroTraceTimeGraph (μ := τ) J[k] 0).normedSpace
    C.normedAddCommGroup C.normedSpace A B (fun d => H[j] d g) (fun d => H[k] d (Z g)) n h₀ h₁ he

end DufetelleMath.MathematicalFinance
