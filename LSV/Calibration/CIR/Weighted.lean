/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Entry
import LSV.ScalarScoreAllMoments

/-!
# The weighted barrier and the coefficient of its singular drift in (4.2)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Weighted
variable (P : Parameters) {α b y : ℝ}

def first (α b y : ℝ) := b*(1+y)^(b-1) - (1-α)*y^(-α)
def second (α b y : ℝ) := b*(b-1)*(1+y)^(b-1-1) + (1-α)*α*y^(-α-1)
def edge (α : ℝ) := P.σ^2/2*(1-α)*(P.ν-α)

theorem edge_pos (ha : α < min P.ν 1) : 0 < edge P α :=
  mul_pos (mul_pos (half_pos (sq_pos_of_pos P.hs)) (sub_pos.mpr (lt_min_iff.mp ha).2))
    (sub_pos.mpr (lt_min_iff.mp ha).1)

theorem derivatives (hα : 0 < α) (ha : α < 1) (hb : 2 ≤ b) (hy : 0 < y) :
    HasDerivAt (Potential.weighted hα ha hb).U (first α b y) y ∧
    HasDerivAt (first α b) (second α b y) y := by
  have hh (r : ℝ) : HasDerivAt (fun z : ℝ => (1+z)^r) (r*(1+y)^(r-1)) y := by
    simpa only [Function.comp_def,mul_one] using
      (hasDerivAt_rpow_const (x := 1+y) (p := r) (Or.inl (by positivity))).comp y
        ((hasDerivAt_id' y).const_add (1:ℝ))
  have he (r : ℝ) := hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')
  constructor
  · have h := ((hh b).const_add (2:ℝ)).sub (he (1-α))
    rw [show (1:ℝ)-α-1 = -α by ring] at h
    exact h
  have h := ((hh (b-1)).const_mul b).sub ((he (-α)).const_mul (1-α))
  convert h using 1
  · rfl
  unfold second
  ring

theorem power (s : ℝ) (hy : 0 < y) :
    P.generator y (s*y^(s-1)) (s*(s-1)*y^(s-1-1)) =
      s*(P.σ^2/2)*(P.ν+s-1)*y^(s-1) - s*P.κ*y^s := by
  have he := P.index
  rw [Parameters.generator,Parameters.drift,rpow_sub_one hy.ne' (y := s-1),rpow_sub_one hy.ne']
  field_simp
  linear_combination -2*s*he

theorem split (α b : ℝ) (hy : 0 < y) :
    P.generator y (first α b y) (second α b y) =
      P.generator y (b*(1+y)^(b-1)) (b*(b-1)*(1+y)^(b-1-1)) -
        edge P α*y^(-α) + (1-α)*P.κ*y^(1-α) := by
  have he := power P (1-α) hy
  rw [show (1:ℝ)-α-1 = -α by ring, show P.ν+(1-α)-1 = P.ν-α by ring] at he
  unfold first second edge Parameters.generator at *
  linarith only [he]

theorem initial {μ : ProbabilityMeasure (ℝ × ℝ)} (hα : 0 < α) (ha : α < 1) (hb : 2 ≤ b)
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun w => w.2^b) (μ : Measure (ℝ × ℝ))) :
    (Potential.weighted hα ha hb).Initial μ := by
  let U := Potential.weighted hα ha hb
  refine ⟨hy,((integrable_const (2:ℝ)).add (((integrable_const (1:ℝ)).add hi).const_mul
    ((2:ℝ)^b))).mono' (U.measurable.comp measurable_snd).aestronglyMeasurable ?_⟩
  filter_upwards [hy] with w hw
  change ‖U.U w.2‖ ≤ 2+2^b*(1+w.2^b)
  rw [Real.norm_of_nonneg (by linarith [U.growth _ hw] : 0 ≤ U.U w.2)]
  exact (sub_le_self _ (rpow_nonneg hw _)).trans
    (add_le_add le_rfl (one_add_rpow_le _ _ hw (by linarith)))

end Weighted

end
end LSV.Calibration.CIR
