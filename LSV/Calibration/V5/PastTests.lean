/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PathOccupation
import LSV.Interval.WeightedEvent

/-!
# Testing ambient generators on events in the past
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}

open LSV.Interval (primitive_increment weighted_integral_balance)

theorem Equation.coefficients (h : Equation H B μ Q p C) :
    Integrable (d.variance p) (d.scalarModel.occupation p) ∧
    Integrable d.b (d.scalarModel.occupation p) ∧
    Integrable (fun w => d.eta w^2) (d.scalarModel.occupation p) ∧
    Integrable (d.covariance p) (d.scalarModel.occupation p) :=
  ⟨h.entries 0,h.entries 3,h.entries 2,h.entries 1⟩

theorem times_test {m : Measure Point} {a : Point → ℝ} (ha : Integrable a m)
    (f : smoothCompactTests) : Integrable (fun w => a w * f w.2) m :=
  ha.mul_bdd (f.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun w => (boundedTest f).norm_coe_le_norm w.2)

def EventTests {s t : ℝ} (W : PastEvent d.scalarModel p C s t) : Prop :=
  ∀ (f : smoothCompactTests) (u v : ℝ → ℝ), Measurable u → Measurable v →
    ContinuousOn v (Icc 0 d.T) →
    (∀ r ∈ Icc 0 d.T, HasDerivWithinAt u (v r) (Icc 0 d.T) r) →
    W.Identity (fun w => u w.1 * f w.2)
      (fun w => v w.1 * f w.2 + u w.1 * d.action p f w)

namespace Equation.PathLaw
variable {h : Equation H B μ Q p C} (W₀ : h.PathLaw L)

variable (A : Set (Paths d.T)) (f : smoothCompactTests)

def expectation (A : Set (Paths d.T)) (L : ProbabilityMeasure (Paths d.T))
    (g : Point → ℝ) (r : ℝ) :=
  ∫ z in A, g (sample d (r,z)) ∂(L : Measure (Paths d.T))

def testValue (f : smoothCompactTests) (w : Point) := f w.2

theorem expectation_at (t : Icc (0:ℝ) d.T) :
    expectation A L (testValue f) t.val =
      ∫ z in A, f (z t) ∂(L : Measure (Paths d.T)) := by
  simp only [expectation,sample_at,testValue]

include W₀

theorem rate_integrable :
    Integrable (d.action p f ∘ sample d)
      (d.scalarModel.clock.prod ((L : Measure (Paths d.T)).restrict A)) :=
  (W₀.pull_integrable (d.action_measurable h.measurable f) (h.action_integrable f)).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)

theorem primitive (t : Icc (0:ℝ) d.T) :
    Integrable (planarPathCoefficientIntegral (d.action p f) d.T d.T_pos.le t.val)
        ((L : Measure (Paths d.T)).restrict A) ∧
      (∫ z in A, planarPathCoefficientIntegral (d.action p f) d.T d.T_pos.le t.val z
        ∂(L : Measure (Paths d.T))) =
      ∫ r in Ioc 0 t.val, expectation A L (d.action p f) r := by
  have ht : volume.restrict (Ioc 0 t.val) ≤ d.scalarModel.clock :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) le_rfl
  have hi := (W₀.rate_integrable A f).mono_measure (Measure.prod_mono ht le_rfl)
  exact ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

theorem restricted_increment (s t : Icc (0:ℝ) d.T) (hst : s ≤ t)
    (hA : MeasurableSet[planarNaturalPathFiltration d.T s] A) :
    expectation A L (testValue f) t.val - expectation A L (testValue f) s.val =
      ∫ r in Ioc s.val t.val, expectation A L (d.action p f) r := by
  have hm := (W₀.martingale f).setIntegral_eq hst hA
  have hi (r : Icc (0:ℝ) d.T) :
      Integrable (fun z => f (z r)) ((L : Measure (Paths d.T)).restrict A) :=
    compact_lift f (ContinuousMap.measurable_eval r)
  let o : Icc (0:ℝ) d.T := ⟨0,le_rfl,d.T_pos.le⟩
  have hi' (r : Icc (0:ℝ) d.T) :
      Integrable (fun z => f (z r) - f (z o)) ((L : Measure (Paths d.T)).restrict A) :=
    (hi r).sub (hi o)
  unfold PlanarCoefficientField.pathGeneratorCompensated at hm
  rw [show h.field.generator f = d.action p f from funext (h.generator_eq f),
    integral_sub (hi' s) (W₀.primitive A f s).1,
    integral_sub (hi' t) (W₀.primitive A f t).1,
    integral_sub (hi s) (hi o),integral_sub (hi t) (hi o),
    (W₀.primitive A f s).2,(W₀.primitive A f t).2] at hm
  have hr : IntegrableOn (expectation A L (d.action p f)) (Icc 0 d.T) :=
    (W₀.rate_integrable A f).integral_prod_left
  rw [← primitive_increment hr s.2 t.2 hst,expectation_at,expectation_at]
  linarith

variable (s t : Icc (0:ℝ) d.T) (A : Set (Paths d.T))

include W₀

theorem scalar_product (f : smoothCompactTests) (u v : ℝ → ℝ)
    (hc : ContinuousOn v (Icc 0 d.T))
    (hd : ∀ r ∈ Icc 0 d.T, HasDerivWithinAt u (v r) (Icc 0 d.T) r)
    (hst : s ≤ t) (hA : MeasurableSet[planarNaturalPathFiltration d.T s] A) :
    u t.val * expectation A L (testValue f) t.val -
      u s.val * expectation A L (testValue f) s.val =
    ∫ r in Ioc s.val t.val,
      v r * expectation A L (testValue f) r + u r * expectation A L (d.action p f) r := by
  rcases hst.eq_or_lt with he|he
  · subst t
    simp
  have hs : Icc s.val t.val ⊆ Icc (0:ℝ) d.T := Icc_subset_Icc s.2.1 t.2.2
  have hi : IntegrableOn (expectation A L (d.action p f)) (Icc 0 d.T) :=
    (W₀.rate_integrable A f).integral_prod_left
  apply weighted_integral_balance (show s.val < t.val from he) (hi.mono_set hs)
    _ (fun r hr => (hd r (hs hr)).mono hs) (hc.mono hs) (right_mem_Icc.mpr hst)
  exact fun r hr => W₀.restricted_increment A f s ⟨r,hs hr⟩ hr.1 hA

theorem event_tests [IsFiniteMeasure (d.scalarModel.occupation p)]
    (hst : s ≤ t) (hA : MeasurableSet[planarNaturalPathFiltration d.T s] A) :
    EventTests (d := d) (W₀.event s t A) := by
  intro f u v hu hv hc hd
  let G := fun w : Point => v w.1 * f w.2 + u w.1 * d.action p f w
  have hm : Measurable G :=
    ((hv.comp measurable_fst).mul (f.property.1.continuous.measurable.comp measurable_snd)).add
      ((hu.comp measurable_fst).mul (d.action_measurable h.measurable f))
  have hi := W₀.pull_integrable hm (show Integrable G (d.scalarModel.occupation p) from
    (d.scalarModel.time_product p (compact_lift _ measurable_snd) hv hc).fun_add
      (d.scalarModel.time_product p (h.action_integrable f) hu fun s hs =>
        (hd s hs).continuousWithinAt))
  have hj := hi.mono_measure (Measure.prod_mono (segment s t) (Measure.restrict_le_self (s := A)))
  have he (r : Icc (0:ℝ) d.T) :
      (∫ z, u r.val * f z ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z r)) =
        u r.val * expectation A L (testValue f) r.val := by
    rw [integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval r)
      (show Measurable (fun z => u r.val * f z) from
        measurable_const.mul f.property.1.continuous.measurable).stronglyMeasurable,
      integral_const_mul,expectation_at]
  unfold PastEvent.Identity
  change (∫ z, u t.val * f z ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z t)) -
      (∫ z, u s.val * f z ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z s)) =
    ∫ w, G w ∂((volume.restrict (Ioc s.val t.val)).prod
      ((L : Measure (Paths d.T)).restrict A)).map (sample d)
  rw [he t,he s,W₀.scalar_product s t A f u v hc hd hst hA,
    integral_map_of_stronglyMeasurable (sample_measurable d) hm.stronglyMeasurable]
  refine Eq.trans ?_ (integral_prod _ hj).symm
  apply integral_congr_ae
  filter_upwards [ae_mono (segment s t) (W₀.rate_integrable A f).prod_right_ae] with r hr
  have hi' : Integrable (fun z => f (sample d (r,z)).2)
      ((L : Measure (Paths d.T)).restrict A) :=
    compact_lift f (ContinuousMap.measurable_eval (scalarTimeClamp d.T d.T_pos.le r))
  change v r * (∫ z in A, f (sample d (r,z)).2 ∂(L : Measure (Paths d.T))) +
    u r * (∫ z in A, d.action p f (sample d (r,z)) ∂(L : Measure (Paths d.T))) =
    ∫ z in A, v r * f (sample d (r,z)).2 + u r * d.action p f (sample d (r,z))
      ∂(L : Measure (Paths d.T))
  change Integrable (fun z => d.action p f (sample d (r,z)))
    ((L : Measure (Paths d.T)).restrict A) at hr
  rw [integral_add (hi'.const_mul (v r)) (hr.const_mul (u r)),integral_const_mul,integral_const_mul]

end Equation.PathLaw
end
end LSV.Calibration.V5
