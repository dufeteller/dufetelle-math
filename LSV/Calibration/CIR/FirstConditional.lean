/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstBase

/-!
# Estimate (39) for the conditional means over a common price occupation measure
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

namespace Step
variable (V : Step D P μ n)


open LSV.Interval (Cylinder)
open Physical (first marginal)

def tail (r : ℝ) (z : ℝ × ℝ) := ∫ y, largePart r y*V.h.p (z,y) ∂ray

theorem tail_positive (hr : 0 ≤ r) (z : ℝ × ℝ) : 0 ≤ V.tail r z := by
  apply integral_nonneg
  intro y
  refine mul_nonneg ?_ (V.h.nonnegative _)
  by_cases h : y ∈ Ioi r
  · simpa only [largePart,indicator_of_mem h,id_eq] using hr.trans (show r ≤ y from le_of_lt h)
  simp [largePart,h]

theorem mean_decomposition (hr : 0 ≤ r)
    (hg : Integrable (fun z => largePart r z.2 * V.h.p z) (D.model P).cylinder) :
    ∀ᵐ z ∂(D.model P).base, V.F.q.q z*V.M z ≤ r*V.F.q.q z + V.tail r z := by
  filter_upwards [V.h.first_eq,V.h.marginal_eq,V.h.weighted_density.1.prod_right_ae,
    V.h.density.1.prod_right_ae,hg.prod_right_ae] with z h₁ h₂ hi hj hk
  unfold M
  rw [← h₁,← h₂]
  change (∫ y, y*V.h.p (z,y) ∂ray) ≤ r*(∫ y, V.h.p (z,y) ∂ray) + V.tail r z
  erw [← integral_const_mul,tail,← integral_add (hj.const_mul r) hk]
  apply integral_mono hi ((hj.const_mul r).add hk)
  intro y
  change y*V.h.p (z,y) ≤ r*V.h.p (z,y)+largePart r y*V.h.p (z,y)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (V.h.nonnegative _)
  by_cases h : y ∈ Ioi r
  · rw [largePart,indicator_of_mem h,id_eq]
    exact le_add_of_nonneg_left hr
  rw [largePart,indicator_of_notMem h,add_zero]
  exact le_of_not_gt h

theorem estimate_thirty_nine (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc 0 D.T, (∫ y, largePart r y ∂V.factor t) ≤ C) :
    (∫ z, largePart (2*r) (V.M z) ∂base D P μ) ≤
      2 * ∫ z, largePart r z.2 * V.h.p z ∂(D.model P).cylinder := by
  have hg := (V.cylinder_tail hy hr h).1
  have hu : Integrable (fun z => largePart (2*r) (V.M z)) (base D P μ) := by
    have hh := V.mean_int.indicator ((measurableSet_Ioi (a := 2*r)).preimage V.M_meas)
    refine hh.congr (ae_of_all _ fun z => ?_)
    by_cases h : 2*r < V.M z <;> simp [largePart,h]
  rw [(V.transfer _).2,integral_prod _ hg,← integral_const_mul]
  refine integral_mono_ae ((V.transfer _).1.mp hu) (hg.integral_prod_left.const_mul 2) ?_
  filter_upwards [V.mean_decomposition hr hg,V.h.fibres] with z he hf
  change V.F.q.q z*largePart (2*r) (V.M z) ≤ 2*V.tail r z
  by_cases hz : V.M z ∈ Ioi (2*r)
  · rw [largePart,indicator_of_mem hz,id_eq]
    linarith only [he,mul_le_mul_of_nonneg_left (show 2*r ≤ V.M z from le_of_lt hz) hf.positive.le]
  rw [largePart,indicator_of_notMem hz,mul_zero]
  exact mul_nonneg two_pos.le (V.tail_positive hr z)



theorem mean_tails (D : Market) (P : Parameters)
    (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ n, ∀ V : Step D P μ n,
      (∫ z, largePart R (V.M z) ∂base D P μ) ≤ ε := by
  have ht := D.pos
  have h := estimate_thirty_seven D P hy hi (by positivity : 0 < ε/(2*D.T))
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually h] with R hR h'
  intro n V
  have hr := div_nonneg hR two_pos.le
  have ha (t) (ht : t ∈ Icc 0 D.T) :
      (∫ y, largePart (R/2) y ∂V.factor t) ≤ ε/(2*D.T) := (h' n V t ht).le
  have he := V.estimate_thirty_nine hy hr ha
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (V.cylinder_tail hy hr ha).2 two_pos.le).trans_eq ?_)
  field_simp


end Step

end FirstMoment

end
end LSV.Calibration.CIR
