/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.WeightedEvent
import LSV.Interval.PastEventFactor
import LSV.Interval.NonExit

/-!
# Non-exit on the law solving the martingale problem

All estimates are derived from the given martingales and their
one-time marginals. No regularity of transition probabilities or
Markov property is used.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


open Clock
variable {L : ProbabilityMeasure (Paths d.T)}

namespace InteriorEquation.PathLaw
variable {h : InteriorEquation P μ Q p C} (H : h.PathLaw L)

include H

theorem event_mass (s t : Icc (0:ℝ) d.T) (hst : s ≤ t) (A : Set (Paths d.T)) :
    (∫ _w, P.C ∂(H.event s t A).middle) = (L : Measure _).real A * (P.C * (t.val - s.val)) := by
  change (∫ _w, P.C ∂((volume.restrict (Ioc s.val t.val)).prod
    ((L : Measure (Paths d.T)).restrict A)).map (sample d)) = _
  rw [integral_map_of_stronglyMeasurable (sample_measurable d) stronglyMeasurable_const,
    integral_prod _ (integrable_const _),setIntegral_const,setIntegral_const,
    volume_real_Ioc,max_eq_left (sub_nonneg.mpr (show s.val ≤ t.val from hst)),smul_eq_mul,smul_eq_mul]
  ring

theorem controlled [IsFiniteMeasure (d.occupation p)]
    (J : FactorTest d) (hj : ∀ w ∈ d.domain, J.factorRate w ≤ P.C) :
    J.Controlled L P := by
  intro s t hst A hA
  let W := H.event s t A
  have he := J.event_factor p (H.event_tests s t A hst hA) h
  have hh (r : Icc (0:ℝ) d.T) :
      (∫ z, J.u (r.val,z.2) ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z r)) =
        ∫ z in A, J.obs r z ∂(L : Measure _) :=
    integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval r)
      (J.value.measurable.comp (measurable_const.prodMk measurable_snd)).stronglyMeasurable
  have : IsFiniteMeasure W.middle := isFiniteMeasure_of_le _ W.middle_le
  rw [← hh s,← hh t,← H.event_mass s t hst A]
  change (∫ z, J.u (t.val,z.2) ∂W.right) - (∫ z, J.u (s.val,z.2) ∂W.left) ≤
    ∫ _w, P.C ∂W.middle
  have he' : (∫ z, J.u (t.val,z.2) ∂W.right) - (∫ z, J.u (s.val,z.2) ∂W.left) =
      ∫ w, J.factorRate w ∂W.middle := he
  rw [he']
  exact integral_mono_ae ((J.factor_balance h).rate.mono_measure W.middle_le)
    (integrable_const _) (ae_mono W.middle_le ((d.occupation_domain p).mono hj))

theorem nonexit [IsFiniteMeasure (d.occupation p)] (hμ : P.Initial μ) :
    ∀ᵐ z ∂(L : Measure (Paths d.T)), ∀ t, (z t).2 ∈ d.I := by
  apply nonexit_of_controlled hμ _ H.lives H.controlled
  rw [H.marginal]
  change (C 0 : Measure (ℝ × ℝ)) = _
  rw [h.initial]

end InteriorEquation.PathLaw
end
end LSV.Interval
