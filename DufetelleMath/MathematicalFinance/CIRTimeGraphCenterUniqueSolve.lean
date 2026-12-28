/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterTransport

/-! Unique weak CIR solutions and their continuous traces agree across localization centers. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTimeGraphCenterSolveGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimeGraphCenterSolveSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) heavy
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ[i] 0
local notation "J[" i "]" => hilbertPivotMass S[i]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G[" i "]" => (zeroTraceTimeGraph (μ := τ) J[i] 0 : Type)
local notation "F[" i "]" => (Lp (V[i] →L[ℝ] ℝ) 2 τ : Type)
local notation "Z" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k heavy
local notation "R" => cirEnergyGraph_changeCenterDual hν hr (j : ℝ) (k : ℝ) heavy

/-- Compatibility of an operator and its load identifies the solutions at
both centers, including their continuous-pivot representatives. -/
theorem cirTimeGraph_changeCenter_of_unique_solve (hT : 0 ≤ T)
    (A₀ : G[j] →L[ℝ] F[j]) (A₁ : G[k] →L[ℝ] F[k])
    (hA : ((R).compLpL 2 τ).comp A₀ = A₁.comp Z) (hInv : Function.Injective A₁)
    (f₀ : F[j]) (f₁ : F[k]) (hf : (R).compLpL 2 τ f₀ = f₁)
    (g₀ : G[j]) (g₁ : G[k]) (hg₀ : A₀ g₀ = f₀) (hg₁ : A₁ g₁ = f₁) :
    Z g₀ = g₁ ∧ cirTimeEnergy_changeCenter ν₀ hr hT heavy j k (zeroTraceTimeEnergyEmbedding hT S[j] g₀) =
      zeroTraceTimeEnergyEmbedding hT S[k] g₁ := by
  have he : Z g₀ = g₁ := hInv (calc
    A₁ (Z g₀) = (R).compLpL 2 τ (A₀ g₀) := DFunLike.congr_fun hA.symm g₀
    _ = (R).compLpL 2 τ f₀ := congrArg (fun f : F[j] => (R).compLpL 2 τ f) hg₀
    _ = f₁ := hf
    _ = A₁ g₁ := hg₁.symm)
  refine ⟨he,?_⟩
  exact (cirZeroTraceTimeGraph_changeCenter_trace hν hr j k heavy hT g₀).symm.trans
    (congrArg (fun g : G[k] => zeroTraceTimeEnergyEmbedding hT S[k] g) he)

end DufetelleMath.MathematicalFinance
