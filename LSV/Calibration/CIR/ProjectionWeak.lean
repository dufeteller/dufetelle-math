/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionMixed

/-!
# Weak limits of the mixed derivative coordinate with Borel weights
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

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}


theorem weak_add {k : Sample → ℝ} {B : ℝ} (hg : L.Weak g) (hk : L.Weak k)
    (mg : Measurable g) (mk : Measurable k)
    (bg : ∀ a, ‖g a‖ ≤ C) (bk : ∀ a, ‖k a‖ ≤ B) :
    L.Weak (fun a => g a + k a) := by
  intro w hw
  have he (z) : L.average (fun a => g a+k a) z = L.average g z + L.average k z :=
    integral_add (Integrable.of_bound mg.aestronglyMeasurable _ (ae_of_all _ bg))
      (Integrable.of_bound mk.aestronglyMeasurable _ (ae_of_all _ bk))
  simp_rw [he,mul_add]
  rw [integral_add (hw.mul_bdd (L.average_meas mg).aestronglyMeasurable
    (ae_of_all _ (L.average_bound bg))) (hw.mul_bdd (L.average_meas mk).aestronglyMeasurable
      (ae_of_all _ (L.average_bound bk)))]
  refine ((hg w hw).add (hk w hw)).congr fun n => ?_
  have hm : Measurable (L.observation n) := (F _).sample_meas
  exact (integral_add
    (hw.mul_bdd (mg.comp hm).aestronglyMeasurable (ae_of_all _ fun z => bg _))
    (hw.mul_bdd (mk.comp hm).aestronglyMeasurable (ae_of_all _ fun z => bk _))).symm

theorem weak_S_mul (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hf : Tensor.Regular f) (k : BoundedContinuousFunction Sample ℝ) :
    L.Weak (fun a => k a*S f a) := by
  obtain ⟨A,hA⟩ := hf.bound
  have ht := timesId_regular hf
  let v := ofCompactSupport (timesId f) ht.1.continuous ht.2
  refine L.quotient hi (k.continuous.measurable.mul (S_meas hf.1.continuous.measurable))
    (C := ‖k‖*A) ?_ (k * readLaw v) ?_
  · intro a
    rw [norm_mul]
    exact mul_le_mul (k.norm_coe_le_norm a) (S_bound hA a) (norm_nonneg _) (norm_nonneg _)
  intro a ha
  change k a * R (fun y => y*f y) a = _
  rw [numerator f a ha,mul_left_comm]

theorem weak_mixed (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hf : Tensor.Regular f) : L.Weak (mixed f) := by
  have ht := timesId_regular hf
  let k := ofCompactSupport (timesId f) ht.1.continuous ht.2
  let h := multiplier * readLaw k
  obtain ⟨A,hA⟩ := hf.bound
  refine L.weak_add (L.weighted h) (L.weak_S_mul hi hf multiplier) h.continuous.measurable
    (multiplier.continuous.measurable.mul (S_meas hf.1.continuous.measurable))
    h.norm_coe_le_norm (B := ‖multiplier‖*A) ?_
  intro a
  rw [norm_mul]
  exact mul_le_mul (multiplier.norm_coe_le_norm a) (S_bound hA a)
    (norm_nonneg _) (norm_nonneg _)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
