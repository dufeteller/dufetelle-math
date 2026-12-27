/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JacobiEnvelope

/-!
# Time-independent Jacobi potential and initial law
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
namespace Jacobi

namespace Orders
variable {H : Inputs} (O : Orders H) {t x y z p q : ℝ}


def potential : Potential (data H) where
  U w := O.U w.2
  R w := O.budget w.2
  Ut _ := 0
  Uy w := O.Uy w.2
  Uyy w := O.Uyy w.2
  mU := by unfold U L R; fun_prop
  mR := by unfold budget U loss L R; fun_prop
  mt := measurable_const
  my := by unfold Uy first L R; fun_prop
  myy := by unfold Uyy second L R; fun_prop
  continuous := by
    intro f hf
    have hl (a : ℝ) : ContinuousOn (fun w : ℝ × ℝ => L H w.2^a)
        (Icc 0 H.T ×ˢ I H) := fun w hw =>
      ((continuous_snd.continuousAt.sub continuousAt_const).rpow_const
        (Or.inl (lower H hw.2).ne')).continuousWithinAt
    have hr (a : ℝ) : ContinuousOn (fun w : ℝ × ℝ => R H w.2^a)
        (Icc 0 H.T ×ˢ I H) := fun w hw =>
      ((continuousAt_const.sub continuous_snd.continuousAt).rpow_const
        (Or.inl (upper H hw.2).ne')).continuousWithinAt
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact (continuousOn_const.add (hl _)).add (hr _)
    · exact continuousOn_const
    · exact (continuousOn_const.mul (hl _)).sub (continuousOn_const.mul (hr _))
    exact (continuousOn_const.mul (hl _)).add (continuousOn_const.mul (hr _))
  dt := fun t _ y _ => (hasDerivAt_const t (O.U y)).hasDerivWithinAt
  dy := fun _ _ _ hy => O.deriv₁ hy
  dyy := fun _ _ _ hy => O.deriv₂ hy
  C := O.cost
  C_pos := by
    have := O.hp
    have := O.hq
    have := H.hk
    unfold cost
    positivity
  lower := fun _ _ _ hy => O.one hy
  upper := fun _ _ _ hy => O.dominates hy
  drift := by
    intro t ht x y hy
    rw [zero_add]
    exact O.generator hy
  proper := by
    intro N
    obtain ⟨K,hK,hs,hh⟩ := O.proper N
    exact ⟨K,hK,hs,fun _ _ => hh⟩
  rate := 1
  rate_pos := one_pos
  G _ := 1
  integrable := by
    change IntegrableOn (fun _ => (1:ℝ)) (Ioo H.lo H.hi)
    exact integrableOn_const (by simp)
  majorant := fun _ _ _ hy => exp_le_one_iff.mpr (by rw [neg_one_mul];linarith [O.one hy])
  alpha := 1
  alpha_pos := one_pos
  envelope := by
    obtain ⟨A,hA,h⟩ := O.envelope
    refine ⟨A,hA,fun _ _ y hy => ?_⟩
    rw [abs_zero,add_zero,one_mul]
    exact h _ hy

def Initial (μ : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 ∈ I H) ∧
  Integrable (fun w => exp w.1) (μ : Measure (ℝ × ℝ)) ∧
  Integrable (fun w => O.U w.2) (μ : Measure (ℝ × ℝ))

theorem initial {μ : ProbabilityMeasure (ℝ × ℝ)} (hi : O.Initial μ) : O.potential.Initial μ := hi

end Orders

end Jacobi


end
end LSV.Calibration.V5
