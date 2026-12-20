import Foundations.Analysis.TimeContinuousImageGraphInitialInterval
import Foundations.Analysis.TimeContinuousImageGraphMap

/-! Spatial changes of pivot commute with restriction to an initial time interval. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E E' H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H']
  {t T : ℝ}

local notation "μ[" s "]" => volume.restrict (Ioc 0 s)

/-- The order of time restriction and a commuting change of spatial coordinates does not affect the traced state. -/
theorem timeContinuousImageGraphMap_initialIntervalRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (S : E →L[ℝ] H) (S' : E' →L[ℝ] H') (A : E →L[ℝ] E') (B : H →L[ℝ] H')
    (h : S'.comp A = B.comp S) (u : timeContinuousImageGraph (ht.trans htT) S) :
    timeContinuousImageGraphInitialRestriction ht htT S'
        (timeContinuousImageGraphMap (ht.trans htT) S S' A B h u) =
      timeContinuousImageGraphMap ht S S' A B h (timeContinuousImageGraphInitialRestriction ht htT S u) := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    intro s
    rfl
  · change initialIntervalLpRestriction E' htT (A.compLpL 2 μ[T] u.val.2) =
      A.compLpL 2 μ[t] (initialIntervalLpRestriction E htT u.val.2)
    have hμ : μ[t] ≤ μ[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htT)
    apply Lp.ext
    filter_upwards [initialIntervalLpRestriction_ae htT (A.compLpL 2 μ[T] u.val.2),
      ae_mono hμ (A.coeFn_compLpL u.val.2),A.coeFn_compLpL (initialIntervalLpRestriction E htT u.val.2),
      initialIntervalLpRestriction_ae htT u.val.2] with s hFull h₁ h₂ hShort
    exact hFull.trans (h₁.trans (h₂.trans (congrArg A hShort)).symm)

end DufetelleMath.Analysis
