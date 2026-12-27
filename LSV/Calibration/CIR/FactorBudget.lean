/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorMoment

/-!
# Common first and second moment budgets for the limiting physical densities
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


theorem factor_budget {g : ℝ → ℝ} {M : ℝ} (hm : Measurable g) (hp : ∀ y, 0 ≤ g y)
    (hb : ∀ t ∈ Icc 0 D.T, Integrable (fun z => g z.2) (h.ν t : Measure (ℝ × ℝ)) ∧
      (∫ z, g z.2 ∂(h.ν t : Measure (ℝ × ℝ))) ≤ M) :
    Integrable (fun z => g z.2 * h.p z) (D.model P).cylinder ∧
      (∫ z, g z.2 * h.p z ∂(D.model P).cylinder) ≤ D.T*M := by
  have he : (∫ _ : ℝ, M ∂(D.model P).clock) = D.T*M := by
    change (∫ _ in Icc (0:ℝ) D.T, M) = _
    rw [setIntegral_const,Real.volume_real_Icc_of_le D.pos.le,sub_zero,smul_eq_mul]
  rw [← he]
  refine Model.spatial_mass_bound (d := D.model P)
    ((hm.comp measurable_snd).mul h.measurable)
    (fun z => mul_nonneg (hp _) (h.nonnegative z)) (integrable_const M) ?_
  filter_upwards [h.slices,(D.model P).ae_clock] with t hl ht
  obtain ⟨hi,hh⟩ := hb t (Ioc_subset_Icc_self ht)
  have hg := Model.slice_measurable h.measurable t
  have hn (z) : 0 ≤ Model.slice h.p t z := h.nonnegative _
  rw [hl,Model.sliceLaw,integrable_withDensity_iff_integrable_smul₀'
    hg.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at hi
  rw [hl,Model.sliceLaw,integral_withDensity_ofReal _ _ hg.aemeasurable (ae_of_all _ hn)] at hh
  have hf : Model.slice (fun z => g z.2 * h.p z) t =
      fun z => Model.slice h.p t z * g z.2 := funext fun _ => mul_comm _ _
  rw [Model.spatialMass,hf]
  exact ⟨hi,hh⟩

include W in
theorem cylinder_second (hφ : V5.Tests.Core φ)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    Integrable (fun z => z.2^2*h.p z) (D.model P).cylinder ∧
      (∫ z, z.2^2*h.p z ∂(D.model P).cylinder) ≤ D.T*secondBudget P μ :=
  factor_budget (g := fun y => y^2) (by fun_prop) sq_nonneg (fun _ => W.second_moment hφ hi)

include W in
theorem cylinder_first (hφ : V5.Tests.Core φ)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    (∫ z, Physical.first h.p z ∂(D.model P).base) ≤ D.T*(1+secondBudget P μ) := by
  obtain ⟨hj,hb⟩ := factor_budget (h := h) (g := abs) (by fun_prop) abs_nonneg
    (fun _ => W.first_moment hφ hi)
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
