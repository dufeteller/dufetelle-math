/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungCriterion
import LSV.Calibration.CIR.TensorBalance

/-!
# The joint equation on a general compact tensor test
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
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open LSV.Interval (Balance DominatedLimit Point point measurable_point)
open Tensor (Regular generator)
open Young (R S draw)
variable {u f : ℝ → ℝ}

namespace Step
variable (V : Step D P μ n)


theorem compact_bound (hf : Regular f) : Tensor.Bounded f := by
  obtain ⟨B,hB⟩ := hf.bound
  exact ⟨B,fun _ _ => hB _⟩

theorem tensor (hu : Regular u) (hf : Regular f) :
    Balance (D.model P) (initial μ n) V.law ((D.model P).occupation V.h.p)
      (fun w => u w.2.1*f w.2.2) (generator D P V.h.p u f) := by
  obtain ⟨G,hg,hx,hy,hxx,hxy,hyy⟩ := LSV.Interval.Exhaustion.exists_columns
  have hi (η : ProbabilityMeasure (ℝ × ℝ)) :
      DominatedLimit (η : Measure (ℝ × ℝ)) (fun k z => Tensor.probe hu.1 hf.1 (G k) z)
        (fun z => u z.1*f z.2) := by
    obtain ⟨A,hA⟩ := hu.bound
    obtain ⟨B,hB⟩ := hf.bound
    have hh : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), ‖u z.1*f z.2‖ ≤ A*B := by
      refine ae_of_all _ fun z => ?_
      rw [norm_mul]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA z.1))
    simpa only [mul_one,id_eq] using! (hg.base id).weight hh
  have hb (g : smoothCompactTests) : Balance (D.model P) (initial μ n) V.law
      ((D.model P).occupation V.h.p) (fun w => g w.2) (Physical.action D P V.h.p g) := by
    refine ⟨LSV.Interval.compact_lift g measurable_id,
      fun _ _ => LSV.Interval.compact_lift g measurable_id,V.h.action_integrable g,fun t ht => ?_⟩
    exact sub_eq_iff_eq_add'.mpr (V.h.balance V.core g ht)
  exact Balance.limit (fun k => hb (Tensor.probe hu.1 hf.1 (G k))) (hi _) (fun t _ => hi _)
    (Tensor.columns V.h hu hf.1 (compact_bound hf) (compact_bound hf.slope)
      (compact_bound hf.slope.slope) hg hx hy hxx hxy hyy)

abbrev kernel := draw.comap V.sample V.sample_meas

theorem occupation :
    (D.model P).occupation V.h.p = (base D P μ ⊗ₘ V.kernel).map point := by
  have : IsFiniteMeasure ((D.model P).cylinder.withDensity
      (fun z => ENNReal.ofReal (V.h.p z))) :=
    isFiniteMeasure_withDensity_ofReal V.h.density.1.2
  unfold Model.occupation
  congr 1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_withDensity_ofReal _ _ V.h.measurable.aemeasurable
    (ae_of_all _ V.h.nonnegative),Measure.integral_compProd (g.integrable _)]
  exact (V.price_transfer (f := g) (V.h.density.1.mul_bdd
    g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm))).symm

end Step

end FirstMoment

end
end LSV.Calibration.CIR
