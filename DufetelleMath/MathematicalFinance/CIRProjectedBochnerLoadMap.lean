/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRank

/-! Bounded linear maps for the physical flux load and projected heavy rank. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirProjectedLoadMapGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirProjectedLoadMapGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

section FluxLoad

variable (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

/-- At fixed scores and shift, forming the physical dual load is bounded linear in the normalized flux pair. -/
noncomputable def cirBochnerTranslatedFluxLoadMap (L σ : W[heavy]) (d : ℝ) : F[heavy] →L[ℝ] Z[heavy] :=
  let b := bochnerPair (cirBochnerTranslatedScore hν hr j heavy d false L)
    (cirBochnerTranslatedScore hν hr j heavy d true σ)
  (lpTopOperatorFamily (X := H[heavy] × H[heavy]) («Y» := Y[heavy]) τ 2
    (cirFluxSourceOperatorClass hν hr j heavy b)).comp (cirBochnerPriceShiftFluxPair hν hr j heavy d)

@[simp]
theorem cirBochnerTranslatedFluxLoadMap_apply (L σ : W[heavy]) (d : ℝ) (f : F[heavy]) :
    cirBochnerTranslatedFluxLoadMap hν hr j heavy L σ d f = cirBochnerTranslatedFluxLoad hν hr j heavy L σ f d := rfl

end FluxLoad

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "C" => ContinuousLinearMap.id ℝ V[false]-cirClosedConstantMeanLift hν hr j false
local notation "U" => (Lp V[false] 2 τ : Type)

/-- The nonlocal heavy correction is bounded linear in the entire light state.
The centered projection is applied before forming its horizontal rank flux. -/
noncomputable def cirFullHeavyProjectedBochnerLoadMap (a b c L σ : W[true]) : U →L[ℝ] Z[true] :=
  let R := bochnerBilinearMixed (μ := τ) (p := 2) (cirHeavyRankFluxCoefficientMap hν hr j)
    (bochnerPair a (bochnerPair b c))
  let I := (ContinuousLinearMap.inl ℝ H[true] H[true]).compLpL 2 τ
  (cirBochnerTranslatedFluxLoadMap hν hr j true L σ 0).comp ((I.comp R).comp ((C).compLpL 2 τ))

@[simp]
theorem cirFullHeavyProjectedBochnerLoadMap_apply (a b c L σ : W[true]) (u : U) :
    cirFullHeavyProjectedBochnerLoadMap hν hr j a b c L σ u = cirFullHeavyProjectedBochnerLoad hν hr j a b c L σ u := rfl

end DufetelleMath.MathematicalFinance
