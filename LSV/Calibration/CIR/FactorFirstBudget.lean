/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorBudget
import LSV.Calibration.CIR.FactorFirst

/-!
# The first moment identity at the rank limit and its uniform bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open FactorProbe HestonPreparation
variable {h} {r s t : ℝ}
namespace WeakSolution
variable (W : h.WeakSolution L)


def firstBudget (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  P.θ + ∫ z, z.2 ∂(μ : Measure (ℝ × ℝ))

include W in
theorem exact_first (hφ : V5.Tests.Core φ)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T) :
    Integrable Prod.snd (h.ν t : Measure (ℝ × ℝ)) ∧
    (∫ z, z.2 ∂(h.ν t : Measure (ℝ × ℝ))) =
      P.θ + ((∫ z, z.2 ∂(μ : Measure (ℝ × ℝ)))-P.θ)*P.d t := by
  rcases ht.1.eq_or_lt with h₀|h₀
  · rw [← h₀,h.start]
    simpa [Parameters.d] using hi
  have he := W.factor_transition hφ ⟨h₀,ht.2⟩
  have hm : Measurable (fun y : ℝ => y) := measurable_id
  have hh := he.first_exact ((integrable_map_measure hm.aestronglyMeasurable
    measurable_snd.aemeasurable).mpr hi)
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hk := P.hk
  have hs := P.hs
  unfold Parameters.ν Parameters.c cirC Parameters.d
  field_simp
  ring

include W in
theorem linear_moment (hφ : V5.Tests.Core φ)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T) :
    Integrable (fun z => |z.2|) (h.ν t : Measure (ℝ × ℝ)) ∧
    (∫ z, |z.2| ∂(h.ν t : Measure (ℝ × ℝ))) ≤ firstBudget P μ := by
  obtain ⟨hj,hh⟩ := W.exact_first hφ hi ht
  have hn : 0 ≤ ∫ z, z.2 ∂(μ : Measure (ℝ × ℝ)) := by
    rw [← h.start]
    exact integral_nonneg_of_ae (h.lives 0)
  rw [integral_congr_ae ((h.lives t).mono fun _ hz => abs_of_nonneg hz),hh]
  refine ⟨hj.abs,add_le_add le_rfl ?_⟩
  have hd : 0 < P.d t := exp_pos _
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ P.ht.le) hd.le).trans
    (mul_le_of_le_one_right hn (scales P ht.1).2)

include W in
theorem cylinder_linear (hφ : V5.Tests.Core φ)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    (∫ z, Physical.first h.p z ∂(D.model P).base) ≤ D.T*firstBudget P μ := by
  obtain ⟨hj,hb⟩ := factor_budget (h := h) (g := abs) (by fun_prop) abs_nonneg
    (fun _ => W.linear_moment hφ hi)
  have he : (fun z => |z.2| * h.p z) =ᵐ[(D.model P).cylinder] fun z => z.2*h.p z := by
    filter_upwards [(D.model P).ae_domain] with z hz
    rw [abs_of_pos (show 0 < z.2 from hz.2)]
  rw [integral_congr_ae he,integral_prod _ (hj.congr he)] at hb
  exact hb

end WeakSolution
end Limit

end Sequence

end
end LSV.Calibration.CIR
