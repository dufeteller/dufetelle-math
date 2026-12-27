/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSignal

/-!
# Uniform control of the two logarithmic derivatives of a mollified density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {v w : ℝ}

namespace Scale
variable (W : Scale N r x L q f)
include W


theorem kernel_bound (hg : Continuous g) (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y)
    {k : ℝ → ℝ} (hz : ∀ y, r < |y| → k y = 0)
    (hc : 0 ≤ C) (ha : 0 < a) (hk : ∀ y, a*|k y| ≤ C*base r y^(N-1)) :
    a * |(∫ y, k (x-y)*g y) / mix N r q x| ≤ 2*C*L := by
  let h := fun y => base r (x-y)
  have he : Continuous h := bump_smooth.continuous.comp
    ((continuous_const.sub continuous_id).div_const r)
  have hi : IntegrableOn (fun y => h y^(N-1)*|g y|) (ball r x) :=
    ((he.pow _).mul hg.abs).continuousOn.integrableOn_compact isCompact_Icc
  have ht := mix_eq W.degree W.positive q x
  have hu : (∫ y in ball r x, h y^(N-1)*|g y|) ≤ 2*L*mix N r q x := by
    rw [ht]
    exact W.bound hg hs he (fun _ => (base_range _ _).1)
      ((mix_lower W.degree W.positive W.qc W.qp _).trans_eq ht)
  have hm := mix_pos W.degree W.positive W.qc W.qp x
  rw [abs_div,abs_of_pos hm,← mul_div_assoc,div_le_iff₀ hm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball r x)
      (fun y hy => by rw [hz _ (by rw [abs_sub_comm]; exact lt_of_not_ge (mt mem_ball.mpr hy)),
        zero_mul]),← abs_of_pos ha,← abs_mul,← integral_const_mul,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun y => ?_)).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hu hc).trans_eq (by ring)
  rw [norm_mul,Real.norm_of_nonneg ha.le,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc,← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (hk _) (abs_nonneg _)

theorem spatial (hg : Continuous g) (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y) :
    |mix N r g x / mix N r q x| ≤ 2*L := by
  have hn := W.degree
  have ht (y : ℝ) : 1*|kernel N r y| ≤ 1*base r y^(N-1) := by
    have hu := base_range r y
    rw [kernel,abs_of_nonneg (pow_nonneg hu.1 _),one_mul,one_mul]
    exact pow_le_pow_of_le_one hu.1 hu.2 (Nat.sub_le _ _)
  simpa only [one_mul,mul_one,mix] using W.kernel_bound hg hs
    (fun y hy => vanish hn W.positive hy.le) zero_le_one one_pos ht

theorem temporal (hg : Continuous g) (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y)
    (hc : 0 ≤ C) (hk : ∀ y, r*|deriv (kernel N r) y| ≤ C*base r y^(N-1)) :
    r * |(∫ y, deriv (kernel N r) (x-y)*g y) / mix N r q x| ≤ 2*C*L := by
  apply W.kernel_bound hg hs _ hc W.positive hk
  intro y hy
  exact image_eq_zero_of_notMem_tsupport fun h => hy.not_ge (by
    simpa using mem_ball.mp (support W.degree W.positive (tsupport_deriv_subset h)))

end Scale

end LogApprox
end
end LSV.Calibration.CIR
