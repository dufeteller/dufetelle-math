/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.VectorPathConditionalCoupling
import LSV.LocalizedContinuousLevelStops
import LSV.PlanarCompactTestLocalization
import LSV.ScalarPathBracketTime

/-! Compact stopping for adapted continuous paths. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
namespace LSV

/-- The exit time of an adapted continuous planar path is a stopping time. -/
theorem planarPathExit_adapted {T : ℝ} [Fact (0 ≤ T)] {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)) (Z : Ω → VectorPath T)
    (hZ : StronglyAdapted ℱ (fun t ω => Z ω t)) (r : ℝ) :
    IsStoppingTime ℱ (fun ω => (planarPathExit T Fact.out r (Z ω) : WithTop (Icc (0 : ℝ) T))) := by
  apply energyLevelStop_isStoppingTime ℱ (fun t ω => ‖planarStoppedPath t (Z ω)‖) _
    (fun ω => planarStoppedPath_norm_continuous (Z ω))
    (fun ω => planarStoppedPath_norm_monotone (Z ω)) r
  intro t
  have hm : Measurable[ℱ t] (fun ω => planarStoppedPath t (Z ω)) :=
    (@ContinuousMap.measurable_iff_eval (Icc (0 : ℝ) T) (ℝ × ℝ)
      _ _ _ _ _ _ _ _ Ω (ℱ t) _).2 (fun u =>
        ((hZ (min u t)).mono (ℱ.mono (min_le_right _ _))).measurable)
  letI : MeasurableSpace Ω := ℱ t
  exact hm.norm.stronglyMeasurable

/-- At positive times up to exit, the path is in the closed ball. -/
theorem norm_le_of_positive_time_before_planar_exit
    {T s r : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) (hsp : 0 < s) (Z : VectorPath T)
    (hle : s ≤ (planarPathExit T hT r Z).val) :
    ‖Z (scalarTimeClamp T hT s)‖ ≤ r := by
  have hsc := scalarTimeClamp_value T hT s hs
  have hu : ‖Z ⟨0, le_rfl, hT⟩‖ < r := by
    by_contra! h
    rw [planarPathExit_zero_of_initial_ge T hT r Z h] at hle
    exact hsp.not_ge hle
  have h := planarPathExit_stopped_norm_le T hT r Z hu (scalarTimeClamp T hT s)
  have ht : scalarTimeClamp T hT s ≤ planarPathExit T hT r Z := by
    change (scalarTimeClamp T hT s).val ≤ _
    rwa [hsc]
  rwa [min_eq_left ht] at h

end LSV
