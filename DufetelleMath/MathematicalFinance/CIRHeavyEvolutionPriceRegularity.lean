/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyRankFluxOrbit
import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity

/-! Passing finite price regularity from the light solution to the heavy local equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyHigherGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyHigherGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j false : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "Uc" => (Lp Vc 2 τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "S" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true τ d
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d false
local notation "Jc" => cirCenteredGraphMass hν hr j false
local notation "J₁" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₁ 0)
local notation "Gc" => (zeroTraceTimeGraph (μ := τ) Jc 0 : Type)
local notation "G₁" => (zeroTraceTimeGraph (μ := τ) J₁ 0 : Type)
local notation "I" => Submodule.subtypeL (cirCenteredGraphSubmodule hν hr j false)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] in
/-- Forgetting the dual component and the centering constraint preserves
smoothness of the light graph orbit in the full Bochner state space. -/
theorem contDiff_cirUncenteredBochnerOrbit_of_centeredGraph (g : Gc) {n : ℕ∞ω}
    (hg : ContDiff ℝ n (fun d => cirCenteredZeroTracePriceShift hν hr j false d g)) :
    ContDiff ℝ n (fun d => (P d).compLpL 2 τ ((I).compLpL 2 τ g.val.1)) := by
  let E := (ContinuousLinearMap.fst ℝ Uc (Lp (Vc →L[ℝ] ℝ) 2 τ)).comp
    (zeroTraceTimeGraph (μ := τ) Jc 0).subtypeL
  let L := ((I).compLpL 2 τ).comp E
  have he (d : ℝ) : L (cirCenteredZeroTracePriceShift hν hr j false d g) =
      (P d).compLpL 2 τ ((I).compLpL 2 τ g.val.1) := by
    change (I).compLpL 2 τ ((Pc d).compLpL 2 τ g.val.1) = (P d).compLpL 2 τ ((I).compLpL 2 τ g.val.1)
    have hI : (I).comp (Pc d) = (P d).comp I := rfl
    have h₁ := DFunLike.congr_fun (compLpL_comp τ 2 I (Pc d)) g.val.1
    have h₂ := DFunLike.congr_fun (compLpL_comp τ 2 (P d) I) g.val.1
    have h₃ := congrArg (fun M : Vc →L[ℝ] V => M.compLpL 2 τ g.val.1) hI
    exact h₁.symm.trans (h₃.trans h₂)
  rw [← funext he]
  exact L.contDiff.comp hg

/-- The heavy local solution inherits the common finite price regularity
of the light state, physical coefficients and base flux. -/
theorem contDiff_cirHeavyPhysicalEvolutionOrbit_of_light (a D c L σ q : W) (f : F)
    (g₀ : Gc) (g₁ : G₁) (n : ℕ)
    (hCoeff : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => S d b))
    (hFlux : ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j true d f))
    (hLight : ContDiff ℝ n (fun d => cirCenteredZeroTracePriceShift hν hr j false d g₀))
    (hInv : (zeroTraceEvolutionOfClass J₁ (cirBochnerTranslatedSpatialForm hν hr ξ j true false a D c L σ q 0)).IsInvertible)
    (hg : zeroTraceEvolutionOfClass J₁ (cirBochnerTranslatedSpatialForm hν hr ξ j true false a D c L σ q 0) g₁ =
      cirBochnerTranslatedFluxLoad hν hr j true L σ (f+cirBochnerHeavyRankFluxPair hν hr j a D c ((I).compLpL 2 τ g₀.val.1)) 0) :
    ContDiff ℝ n (fun d => cirZeroTracePriceShift hν hr j true d g₁) := by
  let u := (I).compLpL 2 τ g₀.val.1
  let r := cirBochnerHeavyRankFluxPair hν hr j a D c u
  have hu := contDiff_cirUncenteredBochnerOrbit_of_centeredGraph hν hr j g₀ hLight
  have hR := contDiff_cirBochnerHeavyRankFluxPairOrbit hν hr j a D c u (hCoeff a (by simp))
    (hCoeff D (by simp)) (hCoeff c (by simp)) hu
  have hF : ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j true d (f+r)) := by
    simpa only [map_add] using hFlux.add hR
  exact contDiff_cirLocalPhysicalEvolutionOrbit hν hr ξ j true a D c L σ q (f+r) g₁ n hCoeff hF hInv hg

end DufetelleMath.MathematicalFinance
