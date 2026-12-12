import Foundations.Analysis.TimeEnergyOperator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Complete Bochner graphs with a continuous lower-order representative. -/

open MeasureTheory Set

namespace DufetelleMath.Analysis

noncomputable section

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private def continuousImageGraph_toLp {T : ℝ} (hT : 0 ≤ T) :
    C(Time T, V) →L[ℝ] Lp V 2 (timeMeasure T) :=
  (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM V ℝ (clampTimeInterval hT)).comp
      (ContinuousMap.linearIsometryBoundedOfCompact (Time T) V ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem continuousImageGraph_toLp_ae {T : ℝ} (hT : 0 ≤ T) (g : C(Time T,V)) :
    continuousImageGraph_toLp hT g =ᵐ[timeMeasure T] fun t => g (clampTimeInterval hT t) :=
  BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ _

private def continuousImageGraph_difference {T : ℝ} (hT : 0 ≤ T) (R : E →L[ℝ] V) :
    (C(Time T,V) × Lp E 2 (timeMeasure T)) →L[ℝ] Lp V 2 (timeMeasure T) :=
  (continuousImageGraph_toLp hT).comp (ContinuousLinearMap.fst ℝ _ _) -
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
  change continuousImageGraph_toLp hT u - R.compLpL 2 (timeMeasure T) v = 0 ↔ _
  rw [sub_eq_zero]
  let a := continuousImageGraph_toLp hT u
  let b := R.compLpL 2 (timeMeasure T) v
  have ea : a =ᵐ[timeMeasure T] fun t => u (clampTimeInterval hT t) := continuousImageGraph_toLp_ae hT u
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
