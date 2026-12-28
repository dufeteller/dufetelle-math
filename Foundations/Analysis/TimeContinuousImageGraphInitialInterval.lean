/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialIntervalGraphRestriction
import Foundations.Analysis.ZeroTraceTimeEnergyEmbedding

/-! Contractive restriction of continuous-pivot energy to an initial time interval. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {t T : ℝ}

local notation "μ[" s "]" => volume.restrict (Ioc 0 s)
local notation "I[" s "]" => ↥(Icc (0 : ℝ) s)

/-- The natural inclusion of a shorter compact initial interval. -/
def initialIntervalTimeInclusion (htT : t ≤ T) : C(I[t],I[T]) :=
  ⟨fun s => ⟨s,s.prop.1,s.prop.2.trans htT⟩,continuous_subtype_val.subtype_mk _⟩

/-- Restrict the continuous trace and the Bochner state to the same shorter interval. -/
noncomputable def timeContinuousImageGraphInitialRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (S : V →L[ℝ] H) : timeContinuousImageGraph (ht.trans htT) S →L[ℝ] timeContinuousImageGraph ht S := by
  let P := ContinuousMap.compCLM ℝ H (initialIntervalTimeInclusion htT)
  let Q := initialIntervalLpRestriction V htT
  let F := (P.comp (ContinuousLinearMap.fst ℝ C(I[T],H) (Lp V 2 μ[T]))).prod
    (Q.comp (ContinuousLinearMap.snd ℝ C(I[T],H) (Lp V 2 μ[T])))
  refine (F.comp (timeContinuousImageGraph (ht.trans htT) S).subtypeL).codRestrict _ fun g => ?_
  change (P g.val.1,Q g.val.2) ∈ timeContinuousImageGraph ht S
  apply (mem_timeContinuousImageGraph_iff ht S _ _).mpr
  have h := (mem_timeContinuousImageGraph_iff (ht.trans htT) S _ _).mp g.prop
  have hμ : μ[t] ≤ μ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
  filter_upwards [ae_mono hμ h,initialIntervalLpRestriction_ae htT g.val.2,
    ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hFull hShort hs
  have hs₀ : s ∈ Icc 0 t := ⟨hs.1.le,hs.2⟩
  have hs₁ : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans htT⟩
  change g.val.1 (initialIntervalTimeInclusion htT (clampTimeInterval ht s)) = S (Q g.val.2 s)
  rw [hShort,← hFull,clampTimeInterval_apply_of_mem ht hs₀,
    clampTimeInterval_apply_of_mem (ht.trans htT) hs₁]
  rfl

/-- The two coordinates of initial interval restriction. -/
theorem timeContinuousImageGraphInitialRestriction_val (ht : 0 ≤ t) (htT : t ≤ T)
    (S : V →L[ℝ] H) (g : timeContinuousImageGraph (ht.trans htT) S) :
    (timeContinuousImageGraphInitialRestriction ht htT S g).val =
      (g.val.1.comp (initialIntervalTimeInclusion htT),initialIntervalLpRestriction V htT g.val.2) := rfl

/-- Keeping an initial interval can only decrease the continuous-pivot energy norm. -/
theorem norm_timeContinuousImageGraphInitialRestriction_le (ht : 0 ≤ t) (htT : t ≤ T)
    (S : V →L[ℝ] H) (g : timeContinuousImageGraph (ht.trans htT) S) :
    ‖timeContinuousImageGraphInitialRestriction ht htT S g‖ ≤ ‖g‖ := by
  change ‖(timeContinuousImageGraphInitialRestriction ht htT S g).val‖ ≤ ‖g.val‖
  rw [timeContinuousImageGraphInitialRestriction_val,Prod.norm_def,Prod.norm_def]
  exact max_le_max ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
    g.val.1.norm_coe_le_norm (initialIntervalTimeInclusion htT s))
    (norm_initialIntervalLpRestriction_apply_le htT g.val.2)

section Hilbert

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- The pivot trace of the restricted zero-trace evolution is the restriction of its full trace. -/
theorem zeroTraceTimeEnergyEmbedding_initialIntervalRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (S : E →L[ℝ] P) (g : zeroTraceTimeGraph (μ := μ[T]) (hilbertPivotMass S) 0) :
    zeroTraceTimeEnergyEmbedding ht S (zeroTraceInitialIntervalRestriction htT (hilbertPivotMass S) g) =
      timeContinuousImageGraphInitialRestriction ht htT S (zeroTraceTimeEnergyEmbedding (ht.trans htT) S g) := by
  apply timeContinuousImageGraph_eq_of_energy_initial ht S
  · rfl
  · let r := zeroTraceInitialIntervalRestriction htT (hilbertPivotMass S) g
    have hl := (zeroTracePivotTrace_spec ht S r).1
    have hr := (zeroTracePivotTrace_spec (ht.trans htT) S g).1
    exact hl.trans hr.symm

end Hilbert

end DufetelleMath.Analysis
