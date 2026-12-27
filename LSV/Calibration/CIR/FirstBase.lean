/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstLimit
import LSV.Calibration.CIR.SignedLaw
import LSV.Calibration.CIR.PhysicalFibre

/-!
# One price occupation measure for all truncated initial factors
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)


open ProbabilityTheory

def base (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  Fisher.occupation D.T ((D.target P).prices μ) (Classical.choose_spec ((D.target P).coupling μ)).1

instance : IsFiniteMeasure (base D P μ) :=
  Fisher.occupation_finite (Q := (D.target P).prices μ) D.T
    (Classical.choose_spec ((D.target P).coupling μ)).1

theorem same_occupation {T : ℝ} {Q R : ℝ → ProbabilityMeasure ℝ} (hQ : Continuous Q)
    (hR : Continuous R) (he : ∀ t ∈ Ioc 0 T, Q t = R t) :
    Fisher.occupation T Q hQ = Fisher.occupation T R hR := by
  ext A ha
  unfold Fisher.occupation
  rw [Measure.compProd_apply ha,Measure.compProd_apply ha]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ t ∂Fisher.times T, t ∈ Ioc 0 T from
    ae_restrict_mem measurableSet_Ioc] with t ht
  change (Q t : Measure ℝ) _ = (R t : Measure ℝ) _
  rw [he t ht]

namespace Step
variable (V : Step D P μ n)

abbrev M := Physical.mean V.h.p
theorem M_meas : Measurable V.M := Physical.mean_measurable V.h.measurable
theorem M_pos (z : ℝ × ℝ) : 0 < V.M z := Physical.mean_pos _ _

theorem prices : V.F.prices = base D P μ := by
  refine same_occupation V.F.equation.1
    (Q := V.F.Z.Q) (R := (D.target P).prices μ) _ ?_
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  exact (V.h.price t ht').symm.trans (V.common_price ht')

theorem transfer (f : ℝ × ℝ → ℝ) :
    (Integrable f (base D P μ) ↔ Integrable (fun z => V.F.q.q z*f z) (D.model P).base) ∧
    (∫ z, f z ∂base D P μ) = ∫ z, V.F.q.q z*f z ∂(D.model P).base := by
  rw [← V.prices,Sequence.base_plane]
  exact Fisher.density_transfer V.F.q V.F.equation.1 _

theorem mean_int : Integrable V.M (base D P μ) :=
  (V.transfer V.M).1.mpr (V.h.weighted_density.1.integral_prod_left.congr V.h.first_eq)

theorem cylinder_tail (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc 0 D.T, (∫ y, largePart r y ∂V.factor t) ≤ C) :
    Integrable (fun z => largePart r z.2 * V.h.p z) (D.model P).cylinder ∧
      (∫ z, largePart r z.2 * V.h.p z ∂(D.model P).cylinder) ≤ D.T*C := by
  have hm := Transition.largePart_meas r
  refine Sequence.Limit.WeakSolution.factor_budget (h := V.h) hm ?_ ?_
  · intro y
    by_cases h : y ∈ Ioi r
    · simpa only [largePart,indicator_of_mem h,id_eq] using hr.trans (show r ≤ y from le_of_lt h)
    simp [largePart,h]
  intro t ht
  have hi := (V.solution.exact_first V.core
    (by simpa using initial_high n hy (b := 1) zero_le_one) ht).1
  have hh := h t ht
  rw [factor,integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable] at hh
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mp
    (Transition.largePart_int r (marginal_int hi)),hh⟩


end Step

end FirstMoment

end
end LSV.Calibration.CIR
