/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Initial
import LSV.Corollaries.SeriesBounds

/-!
# The time-dependent potential on the half-line
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
namespace Series
variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {ν t y : ℝ} (S : Series d μ ν)

theorem root_le {x u z : ℝ} (hx : 0 < x) (hz : 0 < z) (hu : x^z ≤ u) :
    x ≤ u^(1/z) := by
  have hh := rpow_le_rpow (rpow_pos_of_pos hx z).le hu (by positivity : 0 ≤ 1/z)
  rwa [← rpow_mul hx.le,show z*(1/z) = 1 by field_simp,rpow_one] at hh

theorem proper (N : ℝ) : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ d.I ∧
    ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, S.U (t,y) ≤ N → y ∈ K := by
  let M := max 1 (N / S.m 0)
  have hp := p_pos S.index 0
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hl : 0 < M^(1/p ν 0) := by positivity
  rw [S.half]
  refine ⟨Icc (M^(1/p ν 0))⁻¹ (M^(1/(2:ℝ))),isCompact_Icc,
    fun z hz => lt_of_lt_of_le (inv_pos.mpr hl) hz.1,?_⟩
  intro t ht y (hy : 0 < y) hu
  have hb : y^2 + y^(-p ν 0) ≤ M :=
    (le_div_iff₀' (S.mpos 0) |>.mpr (by linarith [S.lower ht hy])).trans (le_max_right _ _)
  constructor
  · have hh : y⁻¹^(p ν 0) ≤ M := by
      rw [inv_rpow hy.le,← rpow_neg hy.le]
      linarith [sq_nonneg y]
    simpa only [inv_inv] using (inv_le_inv₀ hl (inv_pos.mpr hy)).mpr
      (root_le (inv_pos.mpr hy) hp hh)
  · apply root_le hy (by norm_num : (0:ℝ) < 2)
    rw [rpow_two]
    linarith [(rpow_pos_of_pos hy (-p ν 0))]

theorem technical (ε : ℝ) (he : 0 < ε) : ∃ A : ℝ, 0 < A ∧
    ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
    S.R (t,y) + |sumF S.Ft (t,y)| + |sumF S.Fy (t,y)| + |sumF S.Fyy (t,y)| ≤
      A*exp (ε*S.U (t,y)) := by
  refine ⟨11 * exp (2/(ε*S.m 0)),by positivity,?_⟩
  intro t ht y hy
  rw [S.half] at hy
  change 0 < y at hy
  have ht' : -1 < t := by linarith [ht.1]
  have hh : L (r ν) y ≤ exp (2/(ε*S.m 0))*exp (ε*S.U (t,y)) :=
    envelope (S.mpos 0) he hy (by linarith [S.lower ht hy])
  have hl : 1 ≤ L (r ν) y := one_le_exp (by positivity)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 11))
  unfold R U
  linarith [(le_abs_self _).trans (S.gF.estimate ht' hy),
    (le_abs_self _).trans (S.gD.estimate ht' hy),S.gFt.estimate ht' hy,
    S.gFy.estimate ht' hy,S.gFyy.estimate ht' hy]

theorem good_cont {F : ℕ → ℝ × ℝ → ℝ} (H : Good (r ν) F)
    (half : d.I = Ioi 0) : ContinuousOn (sumF F) (Icc 0 d.T ×ˢ d.I) := by
  rw [half]
  intro w hw
  exact (H.continuous (by linarith [hw.1.1] : -1 < w.1) hw.2).continuousWithinAt

def potential : Potential d where
  U := S.U
  Ut := sumF S.Ft
  Uy := sumF S.Fy
  Uyy := sumF S.Fyy
  R := S.R
  mU := measurable_const.add S.gF.measurable
  mt := S.gFt.measurable
  my := S.gFy.measurable
  myy := S.gFyy.measurable
  mR := (measurable_const.add S.gF.measurable).add S.gD.measurable
  continuous := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact continuousOn_const.add (good_cont S.gF S.half)
    · exact good_cont S.gFt S.half
    · exact good_cont S.gFy S.half
    · exact good_cont S.gFyy S.half
  dt := by
    intro t ht y hy
    rw [S.half] at hy
    exact (S.dt (by linarith [ht.1]) hy).hasDerivWithinAt
  dy := by
    intro t ht y hy
    rw [S.half] at hy
    exact S.dy (by linarith [ht.1]) hy
  dyy := by
    intro t ht y hy
    rw [S.half] at hy
    exact S.dyy (by linarith [ht.1]) hy
  c := S.m 0
  C := 1
  c_pos := S.mpos 0
  C_pos := one_pos
  lower := by
    intro t ht y hy
    rw [S.half] at hy
    exact (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (rpow_pos_of_pos hy _).le) (S.mpos 0).le) 1).trans (S.lower ht hy)
  upper := fun _ ht _ hy => S.upper ht (by rwa [S.half] at hy)
  drift := by
    intro t ht x y hy
    rw [one_mul]
    exact S.drift ht x hy
  proper := S.proper
  envelope := S.technical

theorem admissible : S.potential.Initial μ :=
  ⟨by rw [S.half]; exact S.initial.support,S.initial.price,S.int_U⟩

end Series

end Powers

end
end LSV.Interval.Corollaries
