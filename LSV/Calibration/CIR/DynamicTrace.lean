/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicBalance

/-!
# The cone condition at every time including exceptional times of the density representation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open Tensor (lift generator observable Regular)
open LSV.Interval (Point sliceAverage)
variable {u : ℝ → ℝ} {t : ℝ}


theorem trace_sandwich (hu : Regular u) (hp : ∀ x, 0 ≤ u x) (ht : t ∈ Icc 0 D.T) :
    0 ≤ U.traceMass 0 u t ∧ (1/3)*U.traceMass 0 u t ≤ U.traceMass n u t ∧
    U.traceMass n u t ≤ cap P n * U.traceMass 0 u t := by
  let f := fun j (z : ℝ × ℝ) => observable u P.ν j (t,z)
  have hi (j) : Integrable (f j) (U.h.ν t : Measure (ℝ × ℝ)) :=
    (Tensor.balance U.h U.core hu j).endpoint _ ht
  have he : ∀ᵐ z ∂(U.h.ν t : Measure (ℝ × ℝ)), 0 ≤ f 0 z ∧
      (1/3)*f 0 z ≤ f n z ∧ f n z ≤ cap P n * f 0 z := by
    filter_upwards [U.h.lives t] with z hz
    dsimp only [f,observable]
    rw [(Tensor.agree P.ν n hz).eq_of_nhds,(Tensor.agree P.ν 0 hz).eq_of_nhds]
    rcases hz.eq_or_lt with h|h
    · simp [← h,Tensor.zero]
    obtain ⟨hl,hr⟩ := SmoothCut.reference P.positive n h
    refine ⟨mul_nonneg (hp _) (SmoothCut.level_bounds P.positive 0 h).1.1,?_,?_⟩
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (hp _)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hr (hp _)
  unfold traceMass sliceAverage
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_nonneg_of_ae (he.mono fun _ h => h.1),
    integral_mono_ae ((hi 0).const_mul _) (hi n) (he.mono fun _ h => h.2.1),
    integral_mono_ae (hi n) ((hi 0).const_mul _) (he.mono fun _ h => h.2.2)⟩

theorem trace_cone (hu : Regular u) (hp : ∀ x, 0 ≤ u x) (ht : t ∈ Icc 0 D.T) :
    (U.traceMass n u t,U.traceMass 0 u t) ∈ Chain.cone (1/3) (cap P n) := by
  obtain ⟨hl,hm,hh⟩ := U.trace_sandwich n hu hp ht
  rcases hl.eq_or_lt with h|h
  · refine ⟨1/3,⟨le_rfl,by linarith [cap_one P n]⟩,?_⟩
    dsimp only
    rw [← h,mul_zero] at hm hh ⊢
    exact le_antisymm hh hm
  exact ⟨_,⟨(le_div_iff₀ h).mpr hm,(div_le_iff₀ h).mpr hh⟩, (div_mul_cancel₀ _ h.ne').symm⟩

def bump (j : ℕ) (y x : ℝ) := scalarScaledBump (radius j) (x-y)

theorem bump_regular (j : ℕ) (y : ℝ) : Regular (bump j y) := by
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun x => x-y
      invFun := fun x => x+y
      left_inv := fun _ => sub_add_cancel _ _
      right_inv := fun _ => add_sub_cancel_right _ _
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(scalarScaledBump_smooth _).comp (contDiff_id.sub contDiff_const),
    (V5.bump_compact (radius_pos j)).comp_homeomorph e⟩

theorem bump_dx (j : ℕ) (y : ℝ) :
    deriv (bump j y) = fun x => deriv (scalarScaledBump (radius j)) (x-y) := by
  funext x
  have hd := ((scalarScaledBump_smooth (radius j)).differentiable (by simp) (x-y)).hasDerivAt
  simpa only [mul_one] using! (hd.comp x ((hasDerivAt_id' x).sub_const y)).deriv

end Quadratic.Construction
end
end LSV.Calibration.CIR
