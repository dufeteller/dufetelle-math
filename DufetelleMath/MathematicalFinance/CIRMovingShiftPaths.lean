/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftLoad
import DufetelleMath.MathematicalFinance.CIRMovingShiftFeedback
import DufetelleMath.MathematicalFinance.CIRMovingJetResolution

/-! Translate the four price coefficients only. The tilt and time potential are those of the original path. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "μ[" b "]" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate (μ[b]) : Type)
local notation "X[" b "]" => (Lp (V[b]) 2 τ)
local notation "Y[" b "]" => (Lp ((V[b]) →L[ℝ] ℝ) 2 τ)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μ[b]) 0)
local notation "G[" b "]" => zeroTraceTimeGraph (μ := τ) (J[b]) 0
local notation "test[" b "]" => cirInteriorTestOnGraph ν rate (μ[b])
local notation "T₀[" v "]" => test[false] v
local notation "T₁[" v "]" => test[true] (cirHeavyDividedInteriorTest v)
local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
  (cirMovingWeight_le hν hr (j:ℝ))
local notation "A" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "H[" b "]" => (Lp ℝ 2 (μ[b]) : Type)
local notation "U[" b "]" => (Lp ((H[b]) × (H[b])) 2 τ)
local notation "π₀" => projIcc 0 T hT
local notation "D[" b "]" => cirMovingFluxPath (a₀ := a₀) (a₁ := a₁) (r := r) (ξ := ξ) hν hr j b d
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "S" => cirBochnerFluxData_restrictHeavy (T := T) hν hr (j:ℝ)
local notation "J₀" => cirMovingLightDiagonal hν hr j s d hT'
local notation "A₁" => cirMovingHeavyForm hν hr j s d hT'
local notation "F₀" => cirMovingFullLightRank hν hr j s d hT'
local notation "F₁" => cirMovingFullRankPath hν hr j s d hT' true
local notation "M" => cirPhysicalJetMatches (T := T) hν hr (j:ℝ)
local notation "K₀" => cirMovingFullLightBudget hν hr a₀ a₁ r B ξ
local notation "K₁" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ

variable (h : ℝ)
local notation "P[" b "]" => cirClosedEnergyGraph_priceShift (zero_lt_one.trans hν) hr (j:ℝ) h b
local notation "Q₀[" b "]" => cirClosedEnergyGraph_priceShiftDual hν hr (j:ℝ) h b
local notation "I[" b "]" => cirPriceShiftFluxPair hν hr (j:ℝ) h b

noncomputable def cirMovingTranslatedLight (t : Θ) : V[false] →L[ℝ] V[false] →L[ℝ] ℝ :=
  let ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingShiftLightAt hν hr j ((s t).priceShift h) ξ ((d t).priceShift j h)
    (R-L*t) L ht.1.le ht.2.2.2

noncomputable def cirMovingTranslatedHeavy (t : Θ) : V[true] →L[ℝ] V[true] →L[ℝ] ℝ :=
  cirMovingShiftLocalAt hν hr j true ((s t).priceShift h) ξ ((d t).priceShift j h) (R-L*t) L

noncomputable def cirMovingTranslatedRank (t : Θ) : V[false] →L[ℝ] V[true] →L[ℝ] ℝ :=
  let ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingShiftRankAt hν hr j true ((s t).priceShift h) ((d t).priceShift j h)
    (R-L*t) ht.1.le ht.2.2.2

noncomputable def cirMovingTranslatedFlux (b : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) b)] (t : Θ) :
    (H[b] × H[b]) →L[ℝ] V[b] →L[ℝ] ℝ :=
  cirMovingFluxLoad hν hr j b ((d t).priceShift j h) (R-L*t)
local notation "L₀" => cirMovingTranslatedLight hν hr j s d hT' h
local notation "L₁" => cirMovingTranslatedHeavy hν hr j s d (ξ := ξ) h
local notation "L₂" => cirMovingTranslatedRank hν hr j s d hT' h
local notation "Load[" b "]" => cirMovingTranslatedFlux (a₀ := a₀) (a₁ := a₁) (r := r)
  (ξ := ξ) hν hr j d h b

omit [IsLocallyFiniteMeasure (μ[true])] in
theorem cirMovingTranslatedLight_shift (t : Θ) (u : V[false]) :
    L₀ t (P[false] u) = Q₀[false] (J₀ t u) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hf := DFunLike.congr_fun (congrFun (cirMovingFullLightRank_eq hν hr j s d hT') t) u
  have he := cirMovingShiftLightAt_priceShift hν hr j h (s t) ξ (d t) (R-L*t) L ht.1.le ht.2.2.2 u
  exact he.trans (congrArg (Q₀[false]) (congrArg (A t u - ·) hf.symm))

omit [IsLocallyFiniteMeasure (μ[false])] in
theorem cirMovingTranslatedHeavy_shift (t : Θ) (u : V[true]) :
    L₁ t (P[true] u) = Q₀[true] (A₁ t u) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have he := cirMovingShiftLocalAt_priceShift hν hr j h true (s t) ξ (d t) (R-L*t) L u
  refine he.trans (congrArg (Q₀[true]) ?_)
  ext v
  exact congrArg (· + (L/2) * cirMovingTailPotential hν hr (j:ℝ) true u v)
    (cirMovingLocalForm_heavy hν hr j (s t) ξ (d t) (R-L*t) ht.1.le ht.2.2.2 u v)

theorem cirMovingTranslatedRank_shift (t : Θ) (u : V[false]) :
    L₂ t (P[false] u) = Q₀[true] (F₁ t u) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact cirMovingShiftRankAt_priceShift hν hr j h true (s t) (d t) (R-L*t) ht.1.le ht.2.2.2 u

end DufetelleMath.MathematicalFinance
