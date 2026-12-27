/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.RestrictedGenerator

/-!
# Weighted tests on the restricted law

The scalar product rule is applied only on the chosen time interval.
Its derivative is recovered as an integral against the restricted
occupation by absolute integrability on the full cylinder.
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

variable (s t : Icc (0:ℝ) d.T) (A : Set (Paths d.T))

include H

theorem scalar_product (f : InteriorTest d) (u v : ℝ → ℝ)
    (hc : ContinuousOn v (Icc 0 d.T))
    (hd : ∀ r ∈ Icc 0 d.T, HasDerivWithinAt u (v r) (Icc 0 d.T) r)
    (hst : s ≤ t) (hA : MeasurableSet[planarNaturalPathFiltration d.T s] A) :
    u t.val * expectation A L (testValue f) t.val -
      u s.val * expectation A L (testValue f) s.val =
    ∫ r in Ioc s.val t.val,
      v r * expectation A L (testValue f) r + u r * expectation A L (f.action p) r := by
  rcases hst.eq_or_lt with he|he
  · subst t
    simp
  have hs : Icc s.val t.val ⊆ Icc (0:ℝ) d.T := Icc_subset_Icc s.2.1 t.2.2
  have hi : IntegrableOn (expectation A L (f.action p)) (Icc 0 d.T) :=
    (H.rate_integrable A f).integral_prod_left
  apply weighted_integral_balance (show s.val < t.val from he) (hi.mono_set hs)
    _ (fun r hr => (hd r (hs hr)).mono hs) (hc.mono hs) (right_mem_Icc.mpr hst)
  exact fun r hr => H.restricted_increment A f s ⟨r,hs hr⟩ hr.1 hA

theorem event_tests [IsFiniteMeasure (d.occupation p)]
    (hst : s ≤ t) (hA : MeasurableSet[planarNaturalPathFiltration d.T s] A) :
    (H.event s t A).Tests := by
  intro f u v hu hv hc hd
  let G := fun w : Point => v w.1 * f.φ w.2 + u w.1 * f.action p w
  have hm : Measurable G :=
    ((hv.comp measurable_fst).mul (f.φ.property.1.continuous.measurable.comp measurable_snd)).add
      ((hu.comp measurable_fst).mul (f.action_measurable h.measurable))
  have hi := H.pull_integrable hm (h.weighted f hu hv hc hd).rate
  have hj := hi.mono_measure (Measure.prod_mono (segment s t) (Measure.restrict_le_self (s := A)))
  have he (r : Icc (0:ℝ) d.T) :
      (∫ z, u r.val * f.φ z ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z r)) =
        u r.val * expectation A L (testValue f) r.val := by
    rw [integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval r)
      (show Measurable (fun z => u r.val * f.φ z) from
        measurable_const.mul f.φ.property.1.continuous.measurable).stronglyMeasurable,
      integral_const_mul,expectation_at]
  unfold PastEvent.Identity
  change (∫ z, u t.val * f.φ z ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z t)) -
      (∫ z, u s.val * f.φ z ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z s)) =
    ∫ w, G w ∂((volume.restrict (Ioc s.val t.val)).prod
      ((L : Measure (Paths d.T)).restrict A)).map (sample d)
  rw [he t,he s,H.scalar_product s t A f u v hc hd hst hA,
    integral_map_of_stronglyMeasurable (sample_measurable d) hm.stronglyMeasurable]
  refine Eq.trans ?_ (integral_prod _ hj).symm
  apply integral_congr_ae
  filter_upwards [ae_mono (segment s t) (H.rate_integrable A f).prod_right_ae] with r hr
  have hi' : Integrable (fun z => f.φ (sample d (r,z)).2)
      ((L : Measure (Paths d.T)).restrict A) :=
    compact_lift f.φ (ContinuousMap.measurable_eval (scalarTimeClamp d.T d.T_pos.le r))
  change v r * (∫ z in A, f.φ (sample d (r,z)).2 ∂(L : Measure (Paths d.T))) +
    u r * (∫ z in A, f.action p (sample d (r,z)) ∂(L : Measure (Paths d.T))) =
    ∫ z in A, v r * f.φ (sample d (r,z)).2 + u r * f.action p (sample d (r,z))
      ∂(L : Measure (Paths d.T))
  change Integrable (fun z => f.action p (sample d (r,z)))
    ((L : Measure (Paths d.T)).restrict A) at hr
  rw [integral_add (hi'.const_mul (v r)) (hr.const_mul (u r)),integral_const_mul,integral_const_mul]

end InteriorEquation.PathLaw
end
end LSV.Interval
