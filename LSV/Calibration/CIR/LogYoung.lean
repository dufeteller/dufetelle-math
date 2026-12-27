/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogKernel

/-!
# Controlling weighted derivatives by a local high moment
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


/-- For q > 0 split at |g|/q = T b. This particular Young bound
keeps the high power on the same bump as in the smoothed mass. -/
theorem weighted_young (hn : N ≠ 0) (ht : 0 < L) (hb : 0 ≤ b) (ha : 0 < a)
    (he : a*(|x|/a)^N ≤ y) :
    b^(N-1)*|x| ≤ L*(b^N*a)+y/L^(N-1) := by
  have hy : 0 ≤ y := (show 0 ≤ a*(|x|/a)^N by positivity).trans he
  have hw (v : ℝ) : v^N = v^(N-1)*v := by
    conv => lhs; rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn),pow_succ]
  by_cases hx : |x|/a ≤ L*b
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [hw b]
    have hu := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hx) (pow_nonneg hb (N-1))
    exact hu.trans_eq (by ring)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hu := pow_le_pow_left₀ (mul_nonneg ht.le hb) (le_of_not_ge hx) (N-1)
  have hl := mul_le_mul_of_nonneg_right hu (abs_nonneg x)
  rw [mul_pow] at hl
  apply le_trans _ he
  rw [hw (|x|/a),show a*((|x|/a)^(N-1)*(|x|/a))=(|x|/a)^(N-1)*|x| by field_simp]
  linarith only [hl]

structure Scale (N : ℕ) (r x L : ℝ) (q f : ℝ → ℝ) : Prop where
  degree : N ≠ 0
  positive : 0 < r
  size : 0 < L
  qc : Continuous q
  qp : ∀ y, 0 < q y
  fc : Continuous f
  cost : localMass f r x ≤ L^N * localMass q (r/2) x

theorem Model.scale_data (A : Model I Q E) (hn : N ≠ 0) (hr : 0 < r) (hz : z ∈ slab I) :
    Scale N r z.2 (Model.size N Q E r z) (row Q z.1) (row E z.1) := by
  have hh := A.continuous (t := z.1) hz
  have hp := fun y => A.pos (z.1,y) hz
  refine ⟨hn,hr,one_pos.trans_le (A.size_ge N hr hz),hh.1,hp,hh.2,?_⟩
  rw [A.size_eq hn hr hz,← div_le_iff₀ (local_pos (half_pos hr) hh.1 hp _)]
  exact le_add_of_nonneg_left (div_nonneg (A.cost_pos hz).le (A.pos _ hz).le)

namespace Scale
variable (W : Scale N r x L q f)
include W

theorem bound (hg : Continuous g) (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y)
    {k : ℝ → ℝ} (hk : Continuous k) (hp : ∀ y, 0 ≤ k y)
    (ha : localMass q (r/2) x ≤ ∫ y in ball r x, k y^N*q y) :
    (∫ y in ball r x, k y^(N-1)*|g y|) ≤ 2*L*(∫ y in ball r x, k y^N*q y) := by
  have hi : IntegrableOn (fun y => k y^N*q y) (ball r x) :=
    ((hk.pow _).mul W.qc).continuousOn.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn f (ball r x) := W.fc.continuousOn.integrableOn_compact isCompact_Icc
  have hu : IntegrableOn (fun y => k y^(N-1)*|g y|) (ball r x) :=
    ((hk.pow _).mul hg.abs).continuousOn.integrableOn_compact isCompact_Icc
  have hL := W.size
  apply (setIntegral_mono_on hu ((hi.const_mul L).add (hj.div_const (L^(N-1))))
    measurableSet_Icc (fun y _ => weighted_young W.degree hL (hp y) (W.qp y) (hs y))).trans
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (hj.div_const _),integral_const_mul,integral_div]
  have hw := W.cost.trans (mul_le_mul_of_nonneg_left ha (pow_nonneg hL.le _))
  have he : localMass f r x/L^(N-1) ≤ L*(∫ y in ball r x, k y^N*q y) := by
    rw [div_le_iff₀ (by positivity)]
    exact hw.trans_eq (by
      have hh : L^N=L^(N-1)*L := by
        conv => lhs; rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr W.degree),pow_succ]
      rw [hh]
      ring)
  unfold localMass at he
  linarith only [he]

theorem total_gradient (hg : Continuous g) (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y) :
    (∫ y in ball r x, |g y|) ≤ 2*L*localMass q r x := by
  have he : localMass q (r/2) x ≤ localMass q r x :=
    setIntegral_mono_set (W.qc.continuousOn.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun y => (W.qp y).le)
      (Eventually.of_forall fun y hy => mem_ball.mpr ((mem_ball.mp hy).trans
        (by linarith [W.positive])))
  have hh := W.bound hg hs (k := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (by simpa only [one_pow,one_mul,localMass] using he)
  simpa only [one_pow,one_mul,localMass] using hh

end Scale

end LogApprox
end
end LSV.Calibration.CIR
