/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Lyapunov

/-!
# Weighted potential, moment assumption and Lyapunov coefficients
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Weighted
variable (P : Parameters) {α b y : ℝ}

theorem compare (hα : 0 < α) (ha : α < 1) (hb : 2 ≤ b) (hy : 0 ≤ y) :
    (Potential.weighted hα ha hb).U y ∈
      Icc (1+y^b) ((2+2^b)*(1+y^b)) := by
  have hp : 0 ≤ b := by linarith
  have hs : 0 ≤ 1-α := by linarith
  change 2+(1+y)^b-y^(1-α) ∈ _
  constructor
  · rcases le_total y 1 with h|h
    · have h₁ := rpow_le_one hy h hs
      have h₂ := rpow_le_rpow hy (by linarith : y ≤ 1+y) hp
      linarith
    have hu := rpow_le_rpow_of_exponent_le h (by linarith : 1-α ≤ b-1)
    have he := rpow_le_rpow hy (by linarith : y ≤ 1+y) (by linarith : 0 ≤ b-1)
    have hh := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+y)
    rw [add_mul,one_mul,rpow_sub_one (by linarith : y ≠ 0) b,
      mul_div_cancel₀ _ (by linarith : y ≠ 0),rpow_sub_one (by linarith : 1+y ≠ 0) b,
      mul_div_cancel₀ _ (by linarith : 1+y ≠ 0)] at hh
    rw [rpow_sub_one (by linarith : y ≠ 0) b] at hu
    linarith
  linarith only [one_add_rpow_le y b hy hp,rpow_nonneg hy (1-α),rpow_nonneg hy b]

theorem superlinear (hα : 0 < α) (ha : α < 1) (hb : 2 ≤ b) :
    Tendsto (fun z => (Potential.weighted hα ha hb).U z/z) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop K] with z hz hk
  rw [le_div_iff₀ (by linarith)]
  have he := rpow_le_rpow_of_exponent_le hz hb
  rw [rpow_two] at he
  refine (mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ z)).trans ?_
  linarith [(compare hα ha hb (by linarith : 0 ≤ z)).1]

end Weighted

/-- Select the potential and the sublinear exponent in (5.2) with the
same α. Its expected value is finite under the stated b-moment. -/
theorem weighted_potential (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)} {b : ℝ}
    (hb : 1 + 1/min P.ν 1 < b)
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun w => w.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ (α j : ℝ) (hα : 0 < α) (ha : α < min P.ν 1) (hb' : 2 < b),
      let U := Potential.weighted hα (lt_min_iff.mp ha).2 hb'.le
      U.Initial μ ∧ Tendsto (fun z => U.U z/z) atTop atTop ∧
      1+1/α < b ∧ 1 < j ∧ j < b*α/(1+α) ∧ j*(1+1/α)/b < 1 ∧
      ∃ C c : ℝ, 0 < c ∧ ∀ y > 0,
        P.generator y (Weighted.first α b y) (Weighted.second α b y) ≤
          C - c*Weighted.R α b y := by
  obtain ⟨hb',α,j,hα,ha,ha',hj,hj',hs⟩ := Potential.choose_exponents P.positive hb
  have hh := (lt_min_iff.mp ha).2
  exact ⟨α,j,hα,ha,hb',Weighted.initial hα hh hb'.le hy hi,
    Weighted.superlinear hα hh hb'.le,ha',hj,hj',hs,Weighted.lyapunov P hα ha hb'.le⟩

end
end LSV.Calibration.CIR
