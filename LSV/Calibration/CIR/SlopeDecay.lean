/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SlopeScale

/-!
# Vanishing scaled slope integrals under plain and weighted energies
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


namespace Energy
variable (h : L.Energy .price m G)

theorem slope_bound (m : Mode) (P : Parameters) (G : Cylinder → ℝ) (S : Strip D) (hr : 0 < r) (hs : r ≤ 1) :
    ∀ᵐ z ∂S.area.prod ray, ‖speed m r * (multiplier P r z.2 * G z^2)‖ ≤
      2*(1+bonus P.ν) * (m.w z.2 * G z^2) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (show ∀ᵐ y ∂ray, 0 < y from ae_restrict_mem measurableSet_Ioi)] with z hz
  have hn := mul_nonneg (speed_pos m hr).le (mul_nonneg
    (multiplier_bounds P hr hz).1 (sq_nonneg (G z)))
  rw [Real.norm_of_nonneg hn,← mul_assoc,← mul_assoc _ (m.w z.2)]
  exact mul_le_mul_of_nonneg_right (multiplier_scale m P hr hs hz) (sq_nonneg _)

include h
theorem slope_integrable (S : Strip D) (hr : 0 < r) (hs : r ≤ 1) :
    Integrable (fun z => multiplier P r z.2 * G z^2) (S.area.prod ray) := by
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (speed_pos m hr).ne') _).mp
  have hm := (((multiplier_measurable P r).comp measurable_snd).mul (h.weak.measurable.pow_const 2))
  exact ((h.price_square S).const_mul _).mono' (hm.const_mul _).aestronglyMeasurable
    (slope_bound m P G S hr hs)

theorem slope_decay (S : Strip D) :
    Tendsto (fun r => speed m r * ∫ z, slopeField (multiplier P r) G z ∂S.area)
      (𝓝[>] 0) (𝓝 0) := by
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
  have hl := tendsto_integral_filter_of_dominated_convergence (μ := S.area.prod ray)
    (F := fun r z => speed m r * (multiplier P r z.2 * G z^2))
    (l := 𝓝[>] (0:ℝ)) (f := fun _ => (0:ℝ))
    (fun z => 2*(1+bonus P.ν) * (m.w z.2 * G z^2))
    (ha.mono fun r hr => ((h.slope_integrable S hr.1 hr.2).const_mul _).aestronglyMeasurable)
    (ha.mono fun r hr => slope_bound m P G S hr.1 hr.2)
    ((h.price_square S).const_mul _) (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (show ∀ᵐ y ∂ray, 0 < y from ae_restrict_mem measurableSet_Ioi)] with z hz
      simp_rw [← mul_assoc]
      simpa only [zero_mul] using (multiplier_decay m P hz).mul_const (G z^2))
  rw [MeasureTheory.integral_zero] at hl
  refine hl.congr' ?_
  filter_upwards [ha] with r hr
  rw [integral_const_mul,integral_prod _ (h.slope_integrable S hr.1 hr.2)]
  rfl

end Energy
end Limit

end Sequence

end
end LSV.Calibration.CIR
