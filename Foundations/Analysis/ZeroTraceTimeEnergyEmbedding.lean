/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotTraceMap
import Foundations.Analysis.TimeContinuousImageGraphMap
import Foundations.Analysis.TimeContinuousImageGraphUniqueness

/-! Passing a zero-trace evolution and its price jets to the continuous-pivot energy space. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H) (S' : V' →L[ℝ] H')

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "K" S => (timeContinuousImageGraph hT S : Type _)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "U" => (Lp V 2 τ : Type _)

/-- The state and continuous trace are a bounded observation of the full
zero-trace evolution graph. -/
noncomputable def zeroTraceTimeEnergyEmbedding : (G S) →L[ℝ] (K S) :=
  let energy := (ContinuousLinearMap.fst ℝ U (Lp Y 2 τ)).comp
    (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0).subtypeL
  ((zeroTracePivotTrace hT S).prod energy).codRestrict _ fun g => (zeroTracePivotTrace_spec hT S g).2.1

/-- The embedding has a common budget independent of the time horizon. -/
theorem norm_zeroTraceTimeEnergyEmbedding_apply_le (g : G S) :
    ‖zeroTraceTimeEnergyEmbedding hT S g‖ ≤ Real.sqrt 2*‖g‖ := by
  change max ‖zeroTracePivotTrace hT S g‖ ‖g.val.1‖ ≤ Real.sqrt 2*‖g‖
  have he : ‖g.val.1‖ ≤ ‖g‖ := le_max_left _ _
  have h₂ : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact max_le ((zeroTracePivotTrace hT S).le_of_opNorm_le (norm_zeroTracePivotTrace_le hT S) g)
    (he.trans (le_mul_of_one_le_left (norm_nonneg _) h₂))

/-- A graph map that transports the physical Bochner state transports its
continuous trace if the corresponding pivot square commutes. -/
theorem zeroTraceTimeEnergyEmbedding_intertwines
    (A : V →L[ℝ] V') (B : H →L[ℝ] H') (hS : S'.comp A = B.comp S)
    (Z : (G S) →L[ℝ] (G S')) (hZ : ∀ g, (Z g).val.1 = A.compLpL 2 τ g.val.1) (g : G S) :
    zeroTraceTimeEnergyEmbedding hT S' (Z g) =
      timeContinuousImageGraphMap hT S S' A B hS (zeroTraceTimeEnergyEmbedding hT S g) := by
  apply timeContinuousImageGraph_eq_of_energy_initial hT S'
  · exact hZ g
  · change zeroTracePivotTrace hT S' (Z g) ⟨0,left_mem_Icc.mpr hT⟩ =
      B (zeroTracePivotTrace hT S g ⟨0,left_mem_Icc.mpr hT⟩)
    have h₀ := (zeroTracePivotTrace_spec hT S g).1
    have h₁ := (zeroTracePivotTrace_spec hT S' (Z g)).1
    exact h₁.trans (((congrArg B h₀).trans (map_zero B)).symm)

end DufetelleMath.Analysis
