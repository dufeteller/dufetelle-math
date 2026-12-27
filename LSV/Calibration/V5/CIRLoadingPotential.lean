/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CIRLoadingOrders

/-!
# A common Lyapunov potential without a second-moment requirement
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries LSV.Interval.Corollaries.Powers
namespace CIRLoading

namespace Orders
variable {H : Inputs} (O : Orders H) {p m y z : ℝ}


def potential : Potential (data H) where
  U w := W O.m O.p w.2
  R w := O.R w.2
  Ut _ := 0
  Uy w := W₁ O.m O.p w.2
  Uyy w := W₂ O.m O.p w.2
  mU := by unfold W; fun_prop
  mR := by unfold R W loss; fun_prop
  mt := measurable_const
  my := by unfold W₁; fun_prop
  myy := by unfold W₂; fun_prop
  continuous := by
    intro f hf
    have hu (a : ℝ) : ContinuousOn (fun w : ℝ × ℝ => w.2^a)
        (Icc 0 H.T ×ˢ Ioi 0) := fun w hw =>
      (continuous_snd.continuousAt.rpow_const (Or.inl (ne_of_gt hw.2))).continuousWithinAt
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact (continuousOn_const.add (hu O.m)).add (hu (-O.p))
    · exact continuousOn_const
    · exact (continuousOn_const.mul (hu _)).sub (continuousOn_const.mul (hu _))
    exact (continuousOn_const.mul (hu _)).add (continuousOn_const.mul (hu _))
  dt := fun t _ y _ => (hasDerivAt_const t (W O.m O.p y)).hasDerivWithinAt
  dy := fun _ _ _ hy => deriv₁ O.m O.p hy
  dyy := fun _ _ _ hy => deriv₂ O.m O.p hy
  C := O.cost
  C_pos := O.cost_pos
  lower := fun _ _ _ hy => one hy
  upper := fun _ _ _ hy => O.upper hy
  drift := by
    intro t ht x y hy
    rw [zero_add]
    exact O.generator hy
  proper := by
    intro N
    let M := max 1 N
    have hp := O.pos
    have hm := zero_lt_one.trans O.m_one
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hl : 0 < M^(1/O.p) := by positivity
    refine ⟨Icc (M^(1/O.p))⁻¹ (M^(1/O.m)),isCompact_Icc,
      fun z hz => lt_of_lt_of_le (inv_pos.mpr hl) hz.1,?_⟩
    intro t ht y hy h
    change 0 < y at hy
    have hu : W O.m O.p y ≤ M := h.trans (le_max_right _ _)
    constructor
    · have hh : y⁻¹^O.p ≤ M := by
        rw [Real.inv_rpow hy.le,← Real.rpow_neg hy.le]
        exact (small hy).trans hu
      simpa only [inv_inv] using (inv_le_inv₀ hl (inv_pos.mpr hy)).mpr
        (Series.root_le (inv_pos.mpr hy) hp hh)
    exact Series.root_le hy hm ((Powers.large hy).trans hu)
  rate := 1
  rate_pos := one_pos
  G y := exp (-y)
  integrable := integrableOn_exp_neg_Ioi 0
  majorant := fun _ _ _ hy => exp_le_exp.mpr (by rw [neg_one_mul]; exact neg_le_neg (O.linear hy))
  alpha := 2
  alpha_pos := two_pos
  envelope := by
    obtain ⟨C,hC,h⟩ := total_bound O.pos O.m O.p 0 O.c
    refine ⟨3*C,by positivity,fun t ht y hy => ?_⟩
    change 0 < y at hy
    have hw : 1 ≤ W O.m O.p y := one hy
    have hv : L O.p y ≤ exp (2*W O.m O.p y) :=
      exp_le_exp.mpr (by linarith [O.linear hy,small (q := O.m) (p := O.p) hy])
    have hu := (le_abs_self _).trans ((h y hy).trans (mul_le_mul_of_nonneg_left hv hC.le))
    simp only [total,neg_zero,zero_mul,abs_zero,add_zero] at hu
    rw [abs_zero,add_zero,R]
    linarith only [hu,hw,le_abs_self (W O.m O.p y),le_abs_self (O.c*loss O.p y),
      abs_nonneg (O.c*loss O.p y),abs_nonneg (W₁ O.m O.p y),abs_nonneg (W₂ O.m O.p y)]

def Initial (μ : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 < w.2) ∧
  Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ)) ∧
  Integrable (fun w => w.2^O.m) (μ : Measure (ℝ × ℝ)) ∧
  Integrable (fun w => w.2^(-O.p)) (μ : Measure (ℝ × ℝ))

theorem initial {μ : ProbabilityMeasure (ℝ × ℝ)} (hi : O.Initial μ) : O.potential.Initial μ :=
  ⟨hi.1,hi.2.1,((integrable_const 1).fun_add hi.2.2.1).fun_add hi.2.2.2⟩

end Orders

end CIRLoading

end
end LSV.Calibration.V5
