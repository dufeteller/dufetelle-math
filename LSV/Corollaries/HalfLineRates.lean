/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.HalfLine

/-!
# All positive powers and the open inverse range
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
namespace Series
variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {ν t y : ℝ} (S : Series d μ ν)

theorem rate_of_powers {f : Point → ℝ} {a : ℝ} (hf : ∀ w ∈ d.domain, 0 < f w)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z b : ℝ, 0 < z ∧ 0 < b ∧ 1/z ≤ a+ε ∧
      ∀ w ∈ d.domain, b * f w ^ z ≤ weight S.potential w) :
    Rate d.domain (weight S.potential) f a := by
  intro ε he
  obtain ⟨z,b,hz,hb,hle,hw⟩ := h ε he
  refine ⟨b⁻¹^(1/z),by positivity,fun w h' => ?_⟩
  have hh : f w ^ z ≤ b⁻¹ * max 1 (weight S.potential w) := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀' hb).mpr ((hw w h').trans (le_max_right _ _))
  have hi := root_le (hf w h') hz hh
  rw [mul_rpow (by positivity) (by positivity)] at hi
  rw [abs_of_pos (hf w h')]
  exact hi.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (le_max_left _ _) hle) (by positivity))

theorem ypos {w : Point} (hw : w ∈ d.domain) (hI : d.I = Ioi 0) : 0 < w.2.2 := by
  have := hw.2
  rwa [hI] at this

theorem direct : Rate d.domain (weight S.potential) (fun w => w.2.2) 0 := by
  apply S.rate_of_powers (fun _ hw => ypos hw S.half)
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hq : 0 < q ν n := by linarith [q_ge S.index n]
  refine ⟨q ν n,S.m n,hq,S.mpos n,?_,?_⟩
  · rw [zero_add,div_le_iff₀ hq,mul_comm]
    exact (div_le_iff₀ he).mp (by unfold q; linarith [S.index])
  intro w hw
  have hy := ypos hw S.half
  apply le_trans _ (S.upper hw.1 hy)
  exact ((mul_le_mul_of_nonneg_left (large hy) (S.mpos n).le).trans (S.leF n hw.1 hy)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem inverse : Rate d.domain (weight S.potential) (fun w => w.2.2⁻¹) (1/ν) := by
  apply S.rate_of_powers (fun _ hw => inv_pos.mpr (ypos hw S.half))
  intro ε he
  have hν : 0 < ν := by linarith [S.index]
  have hi : 0 < 1/ν+ε := by positivity
  have hh : 1/(1/ν+ε) < ν := by
    rw [div_lt_iff₀ hi,mul_add,mul_one_div,div_self hν.ne']
    linarith [mul_pos hν he]
  obtain ⟨n,hn⟩ := cofinal hh
  have hp : 0 < p ν n+1 := by linarith [p_pos S.index n]
  refine ⟨p ν n+1,S.m n*(S.term n).c,hp,mul_pos (S.mpos n) (S.term n).posc,?_,?_⟩
  · rw [div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ hi).mp hn).le
  intro w hw
  have hy := ypos hw S.half
  rw [inv_rpow hy.le,← rpow_neg hy.le,show -(p ν n+1) = -p ν n-1 by ring]
  exact (S.leD n hw.1 hy).trans (le_add_of_nonneg_left (S.potential.pos hw.1 hw.2).le)

end Series

end Powers

end
end LSV.Interval.Corollaries
