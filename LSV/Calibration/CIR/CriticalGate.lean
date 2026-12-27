/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TruncatedInverse

/-!
# A vanishing part of the weighted horizontal energy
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

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}

variable {C : ℝ} {n : ℕ}


/-- The factor r/y on the truncated range is crucial at equality in (8.5). -/
def gate (n : ℕ) (y : ℝ) := if radius n ≤ y then radius n/(1+y) else 0

theorem gate_measurable (n : ℕ) : Measurable (gate n) := by
  unfold gate
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop)
    measurable_const

theorem gate_bounds (n : ℕ) {y : ℝ} (hy : 0 < y) : gate n y ∈ Icc 0 (Mode.weighted.w y) := by
  have hp := radius_pos n
  unfold gate
  rw [Mode.w]
  split_ifs with h
  · exact ⟨by positivity,div_le_div_of_nonneg_right h (by positivity)⟩
  exact ⟨le_rfl,by positivity⟩

theorem gate_limit {y : ℝ} (hy : 0 < y) : Tendsto (fun n => gate n y) atTop (𝓝 0) := by
  have ht : Tendsto radius atTop (𝓝 0) := by
    unfold radius
    simpa only [zero_pow (by decide : 3 ≠ 0)] using step_limit.pow 3
  have hh := ht.div_const (1+y)
  rw [zero_div] at hh
  exact hh.congr' ((ht.eventually (ge_mem_nhds hy)).mono fun _ h => (ite_eq_left_iff.mpr (fun hn => False.elim (hn h))).symm)

namespace Energy
variable (h : L.Energy .price .weighted G)

theorem gate_bound (G : Cylinder → ℝ) (S : Strip D) (n : ℕ) :
    ∀ᵐ z ∂S.area.prod ray, ‖gate n z.2 * G z^2‖ ≤ Mode.weighted.w z.2 * G z^2 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (show ∀ᵐ y ∂ray, 0 < y from ae_restrict_mem measurableSet_Ioi)] with z hz
  obtain ⟨hl,hu⟩ := gate_bounds n hz
  rw [Real.norm_of_nonneg (mul_nonneg hl (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

include h
theorem gate_integrable (S : Strip D) (n : ℕ) :
    Integrable (fun z => gate n z.2 * G z^2) (S.area.prod ray) :=
  (h.price_square S).mono' (((gate_measurable n).comp measurable_snd).mul
    (h.weak.measurable.pow_const 2)).aestronglyMeasurable (gate_bound G S n)

theorem gate_decay (S : Strip D) :
    Tendsto (fun n => ∫ z, slopeField (gate n) G z ∂S.area) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := S.area.prod ray)
    (F := fun n z => gate n z.2 * G z^2) (f := fun _ => (0:ℝ))
    (fun z => Mode.weighted.w z.2 * G z^2)
    (fun n => (h.gate_integrable S n).aestronglyMeasurable)
    (h.price_square S) (gate_bound G S) (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (show ∀ᵐ y ∂ray, 0 < y from ae_restrict_mem measurableSet_Ioi)] with z hz
      simpa only [zero_mul] using (gate_limit hz).mul_const (G z^2))
  rw [MeasureTheory.integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => integral_prod _ (h.gate_integrable S n))

end Energy
end Limit

end Sequence

end
end LSV.Calibration.CIR
