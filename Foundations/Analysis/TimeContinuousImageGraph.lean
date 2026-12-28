/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Complete Bochner graphs with a continuous lower-order representative. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.Analysis

noncomputable section

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Embed a continuous time path in Bochner L² using the clamped representative. -/
def clampedContinuousTimeToLp {T : ℝ} (hT : 0 ≤ T) :
    C(Time T, V) →L[ℝ] Lp V 2 (timeMeasure T) :=
  (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM V ℝ (clampTimeInterval hT)).comp
      (ContinuousMap.linearIsometryBoundedOfCompact (Time T) V ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The clamped path represents its Bochner image almost everywhere. -/
theorem clampedContinuousTimeToLp_ae {T : ℝ} (hT : 0 ≤ T) (g : C(Time T,V)) :
    clampedContinuousTimeToLp hT g =ᵐ[timeMeasure T] fun t => g (clampTimeInterval hT t) :=
  BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ _

/-- The clamped path has Bochner norm at most `√T` times its uniform norm. -/
theorem norm_clampedContinuousTimeToLp_le {T : ℝ} (hT : 0 ≤ T) (g : C(Time T, V)) :
    ‖clampedContinuousTimeToLp hT g‖ ≤ Real.sqrt T * ‖g‖ := by
  let f := (BoundedContinuousFunction.compContinuousCLM V ℝ (clampTimeInterval hT))
    ((ContinuousMap.linearIsometryBoundedOfCompact (Time T) V ℝ) g)
  have he : ‖f‖ ≤ ‖g‖ := by
    change ‖(BoundedContinuousFunction.compContinuousCLM V ℝ (clampTimeInterval hT))
      ((ContinuousMap.linearIsometryBoundedOfCompact (Time T) V ℝ) g)‖ ≤ ‖g‖
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (BoundedContinuousFunction.norm_compContinuousCLM_le_one _)
  have hm : (measureUnivNNReal (timeMeasure T) : ℝ) = T := by
    change (timeMeasure T univ).toReal = T
    rw [show timeMeasure T univ = ENNReal.ofReal T by simp [timeMeasure, Real.volume_Ioc], ENNReal.toReal_ofReal hT]
  have hC : ((measureUnivNNReal (timeMeasure T)) ^ ((2 : ℝ≥0∞).toReal⁻¹) : ℝ) = Real.sqrt T := by
    rw [hm, Real.sqrt_eq_rpow]
    norm_num
  change ‖(BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ) f‖ ≤ _
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hb : ‖(BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ : (BoundedContinuousFunction ℝ V) →L[ℝ] Lp V 2 (timeMeasure T))‖ ≤ Real.sqrt T := by
    rw [← hC]
    exact BoundedContinuousFunction.toLp_norm_le (timeMeasure T) (E := V) (p := 2) (𝕜 := ℝ)
  exact mul_le_mul hb he (norm_nonneg _) (Real.sqrt_nonneg _)


private def continuousImageGraph_difference {T : ℝ} (hT : 0 ≤ T) (R : E →L[ℝ] V) :
    (C(Time T,V) × Lp E 2 (timeMeasure T)) →L[ℝ] Lp V 2 (timeMeasure T) :=
  (clampedContinuousTimeToLp hT).comp (ContinuousLinearMap.fst ℝ _ _) -
    (R.compLpL 2 (timeMeasure T)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The graph of a Bochner field with a continuous representative of its
image under a bounded map into a weaker space. -/
def timeContinuousImageGraph {T : ℝ} (hT : 0 ≤ T) (R : E →L[ℝ] V) :
    Submodule ℝ (C(Time T,V) × Lp E 2 (timeMeasure T)) :=
  (continuousImageGraph_difference hT R).ker

/-- The continuous coordinate represents the image of the Bochner field
almost everywhere, precisely when the pair belongs to the graph. -/
theorem mem_timeContinuousImageGraph_iff {T : ℝ} (hT : 0 ≤ T) (R : E →L[ℝ] V)
    (u : C(Time T,V)) (v : Lp E 2 (timeMeasure T)) :
    (u,v) ∈ timeContinuousImageGraph hT R ↔
      (fun t => u (clampTimeInterval hT t)) =ᵐ[timeMeasure T] fun t => R (v t) := by
  change clampedContinuousTimeToLp hT u - R.compLpL 2 (timeMeasure T) v = 0 ↔ _
  rw [sub_eq_zero]
  let a := clampedContinuousTimeToLp hT u
  let b := R.compLpL 2 (timeMeasure T) v
  have ea : a =ᵐ[timeMeasure T] fun t => u (clampTimeInterval hT t) := clampedContinuousTimeToLp_ae hT u
  have eb : b =ᵐ[timeMeasure T] fun t => R (v t) := R.coeFn_compLpL v
  refine ⟨fun h => ea.symm.trans ?_, fun h => Lp.ext (ea.trans (h.trans eb.symm))⟩
  rw [show a = b from h]
  exact eb

/-- The graph is complete with its product norm. -/
theorem completeSpace_timeContinuousImageGraph [CompleteSpace E] [CompleteSpace V]
    {T : ℝ} (hT : 0 ≤ T) (R : E →L[ℝ] V) : CompleteSpace (timeContinuousImageGraph hT R) :=
  (continuousImageGraph_difference hT R).isClosed_ker.completeSpace_coe

end
end DufetelleMath.Analysis
