/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialIntervalGraphRestriction
import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass

/-! Causal restriction of bounded-form evolution equations. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Y" => (X →L[ℝ] ℝ)
local notation "m[" T "]" => volume.restrict (Ioc 0 T)
local notation "G[" T "," J "]" => zeroTraceTimeGraph (μ := m[T]) J 0
local notation "S[" T "]" => Lp (X →L[ℝ] Y) ⊤ m[T]

private theorem classEvolution_ae {T : ℝ} (J : X →L[ℝ] Y) (a : S[T]) (u : G[T,J]) :
    zeroTraceEvolutionOfClass J a u =ᵐ[m[T]] fun t => u.val.2 t + a t (u.val.1 t) := by
  let w := lpTopOperatorFamily m[T] 2 a u.val.1
  filter_upwards [Lp.coeFn_add u.val.2 w,lpTopOperatorFamily_ae a u.val.1] with t hs hw
  change (u.val.2+w : Lp Y 2 m[T]) t = _
  change w t = _ at hw
  rw [hs,Pi.add_apply,hw]

/-- The bounded-form equation commutes with initial interval restriction
whenever the two form representatives agree on the shorter interval. -/
theorem zeroTraceEvolutionOfClass_initialIntervalRestriction {τ T : ℝ} (hτT : τ ≤ T)
    (J : X →L[ℝ] Y) (a : S[T]) (b : S[τ]) (hab : (a : ℝ → X →L[ℝ] Y) =ᵐ[m[τ]] b) :
    (initialIntervalLpRestriction Y hτT).comp (zeroTraceEvolutionOfClass J a) =
      (zeroTraceEvolutionOfClass J b).comp (zeroTraceInitialIntervalRestriction hτT J) := by
  apply ContinuousLinearMap.ext
  intro u
  let r := zeroTraceInitialIntervalRestriction hτT J u
  let F := zeroTraceEvolutionOfClass J a u
  let G := zeroTraceEvolutionOfClass J b r
  change initialIntervalLpRestriction Y hτT F = G
  apply Lp.ext
  have hm : m[τ] ≤ m[T] := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  filter_upwards [initialIntervalLpRestriction_ae hτT F,ae_mono hm (classEvolution_ae J a u),
    classEvolution_ae J b r,initialIntervalLpRestriction_ae hτT u.val.1,
    initialIntervalLpRestriction_ae hτT u.val.2,hab] with t hF hA hB hv hd he
  change F t = _ at hA
  change G t = _ at hB
  rw [hF,hA,hB]
  change u.val.2 t+a t (u.val.1 t) =
    initialIntervalLpRestriction Y hτT u.val.2 t+b t (initialIntervalLpRestriction X hτT u.val.1 t)
  rw [hd,hv,he]

/-- The inverse on an initial interval depends only on the source there. -/
theorem zeroTraceEvolutionOfClass_inverse_initialIntervalRestriction {τ T : ℝ} (hτT : τ ≤ T)
    (J : X →L[ℝ] Y) (a : S[T]) (b : S[τ]) (hab : (a : ℝ → X →L[ℝ] Y) =ᵐ[m[τ]] b)
    (hT : (zeroTraceEvolutionOfClass J a).IsInvertible) (hτ : (zeroTraceEvolutionOfClass J b).IsInvertible) :
    (zeroTraceInitialIntervalRestriction hτT J).comp (zeroTraceEvolutionOfClass J a).inverse =
      (zeroTraceEvolutionOfClass J b).inverse.comp (initialIntervalLpRestriction Y hτT) := by
  let L := zeroTraceEvolutionOfClass J a
  let R := zeroTraceEvolutionOfClass J b
  apply ContinuousLinearMap.ext
  intro f
  have he := DFunLike.congr_fun (zeroTraceEvolutionOfClass_initialIntervalRestriction hτT J a b hab) (L.inverse f)
  change initialIntervalLpRestriction Y hτT (L (L.inverse f)) =
    R (zeroTraceInitialIntervalRestriction hτT J (L.inverse f)) at he
  rw [hT.self_apply_inverse] at he
  exact (hτ.inverse_apply_eq.mpr he).symm

/-- Extension by zero and contractive graph restriction transfer the
operator norm bound of the full inverse to every initial interval. -/
theorem norm_zeroTraceEvolutionOfClass_inverse_initialInterval_le {τ T : ℝ} (hτT : τ ≤ T)
    (J : X →L[ℝ] Y) (a : S[T]) (b : S[τ]) (hab : (a : ℝ → X →L[ℝ] Y) =ᵐ[m[τ]] b)
    (hT : (zeroTraceEvolutionOfClass J a).IsInvertible) (hτ : (zeroTraceEvolutionOfClass J b).IsInvertible) :
    ‖(zeroTraceEvolutionOfClass J b).inverse‖ ≤ ‖(zeroTraceEvolutionOfClass J a).inverse‖ := by
  let L := zeroTraceEvolutionOfClass J a
  let R := zeroTraceEvolutionOfClass J b
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L.inverse)
  intro f
  obtain ⟨g,hg,hNorm⟩ := exists_initialIntervalLpExtension hτT f
  have he := DFunLike.congr_fun
    (zeroTraceEvolutionOfClass_inverse_initialIntervalRestriction hτT J a b hab hT hτ) g
  change zeroTraceInitialIntervalRestriction hτT J (L.inverse g) = R.inverse (initialIntervalLpRestriction Y hτT g) at he
  rw [hg] at he
  rw [← he,← hNorm]
  exact (norm_zeroTraceInitialIntervalRestriction_apply_le hτT J _).trans (L.inverse.le_opNorm _)

end DufetelleMath.Analysis
