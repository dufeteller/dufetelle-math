/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentSpatialCommutators

/-! Mixed commutator bounds for the local and fibre terms in the tangent currents. -/

open MeasureTheory Set LSV
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private theorem repeatedPartialY_partialX (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (n : ℕ) :
    repeatedPartialY n (partialX f) = partialX (repeatedPartialY n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialY (repeatedPartialY n (partialX f)) = partialX (partialY (repeatedPartialY n f))
    rw [ih, smooth_partialX_partialY_commute _ (repeatedPartialY_smooth n f sf)]

private theorem mixedPartial_reorder (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (m n : ℕ) :
    mixedPartial (m,n) f = repeatedPartialY n (repeatedPartialX m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change partialX (mixedPartial (m,n) f) = repeatedPartialY n (partialX (repeatedPartialX m f))
    rw [ih, repeatedPartialY_partialX _ (repeatedPartialX_smooth m f sf)]

private theorem periodic_repeatedPartialX (Lx Ly : ℝ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u Lx Ly) (m : ℕ) :
    PeriodicXY (repeatedPartialX m u) Lx Ly := by
  induction m with
  | zero => exact pu
  | succ m ih => exact periodicXY_partialX _ _ _ (repeatedPartialX_smooth m u su) ih

/-- The factor derivatives of the mixed fibre commutator land entirely on
one coefficient or the other. The remaining price commutator is given by
the price Leibniz expansion. -/
theorem mixedPartial_tangentFibreOperator_commutator (Lx Ly : ℝ) (hLy : 0 ≤ Ly)
    (a b u : ℝ × ℝ → ℝ) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u)
    (pb : PeriodicXY b Lx Ly) (pu : PeriodicXY u Lx Ly) (m n : ℕ) :
    mixedPartial (m,n) (tangentFibreOperator Ly a b u) - tangentFibreOperator Ly a b (mixedPartial (m,n) u) =
      (repeatedPartialX m (tangentFibreOperator Ly (repeatedPartialY n a) b u) -
        tangentFibreOperator Ly (repeatedPartialY n a) b (repeatedPartialX m u)) +
      (tangentFibreOperator Ly (repeatedPartialY n a) b (repeatedPartialX m u) -
        (-1 : ℝ)^n • tangentFibreOperator Ly a (repeatedPartialY n b) (repeatedPartialX m u)) := by
  have ho : mixedPartial (m,n) (tangentFibreOperator Ly a b u) =
      repeatedPartialX m (tangentFibreOperator Ly (repeatedPartialY n a) b u) :=
    congrArg (repeatedPartialX m) (repeatedPartialY_tangentFibreOperator Ly a b u sa sb su n)
  rw [ho, mixedPartial_reorder u su m n,
    tangentFibreOperator_repeatedPartialY Lx Ly hLy a b _ sa sb (repeatedPartialX_smooth m u su) pb
      (periodic_repeatedPartialX Lx Ly u su pu m)]
  abel

/-- The mixed fibre commutator is bounded by derivatives of the input of
strictly smaller total order. The factor remainder vanishes when the
factor order is zero. -/
theorem lpNorm_tangentFibreOperator_mixedCommutator_le (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u)
    (pb : PeriodicXY b 1 1) (pu : PeriodicXY u 1 1)
    (m n : ℕ) (A B : ℕ → ℝ) (A₀ Bn : ℝ)
    (ha : ∀ j ≤ m, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |repeatedPartialX j (repeatedPartialY n a) z| ≤ A j)
    (hb : ∀ j ≤ m, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |repeatedPartialX j b z| ≤ B j)
    (ha₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |a z| ≤ A₀)
    (hbn : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |repeatedPartialY n b z| ≤ Bn) :
    let μ := rectangleMeasure 1 1
    let bound (j k : ℕ) := (m.choose j : ℝ) * ((m - j).choose k : ℝ) *
      (A j * B k * lpNorm (repeatedPartialX (m - j - k) u) 2 μ)
    lpNorm (mixedPartial (m,n) (tangentFibreOperator 1 a b u) -
      tangentFibreOperator 1 a b (mixedPartial (m,n) u)) 2 μ ≤
      ((∑ k ∈ Finset.range m, bound 0 (k + 1)) +
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - (j + 1) + 1), bound (j + 1) k) +
        (if n = 0 then 0 else (A 0 * B 0 + A₀ * Bn) * lpNorm (repeatedPartialX m u) 2 μ) := by
  intro μ bound
  let an := repeatedPartialY n a
  let um := repeatedPartialX m u
  let SA := repeatedPartialX m (tangentFibreOperator 1 an b u) - tangentFibreOperator 1 an b um
  let SB := repeatedPartialY n (tangentFibreOperator 1 a b um) - tangentFibreOperator 1 a b (repeatedPartialY n um)
  have san : ContDiff ℝ ∞ an := repeatedPartialY_smooth n a sa
  have sum : ContDiff ℝ ∞ um := repeatedPartialX_smooth m u su
  have pum : PeriodicXY um 1 1 := periodic_repeatedPartialX 1 1 u su pu m
  have kernel_smooth (f g v : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
      (sv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (tangentFibreOperator 1 f g v) :=
    sf.mul ((smooth_marginal 1 _ (sg.mul sv)).comp contDiff_fst)
  have hSA : MemLp SA 2 μ := rectangle_continuous_memLp_two 1 1 _
    ((repeatedPartialX_smooth m _ (kernel_smooth an b u san sb su)).continuous.sub
      (kernel_smooth an b um san sb sum).continuous)
  have e : mixedPartial (m,n) (tangentFibreOperator 1 a b u) -
      tangentFibreOperator 1 a b (mixedPartial (m,n) u) = SA + SB := by
    rw [mixedPartial_tangentFibreOperator_commutator 1 1 zero_le_one a b u sa sb su pb pu m n]
    dsimp only [SA, SB, an, um]
    rw [repeatedPartialY_tangentFibreOperator 1 a b _ sa sb sum n,
      tangentFibreOperator_repeatedPartialY 1 1 zero_le_one a b _ sa sb sum pb pum n]
  rw [e]
  refine (lpNorm_add_le hSA (by norm_num)).trans (add_le_add
    (lpNorm_tangentFibreOperator_priceCommutator_le an b u san sb su m A B ha hb) ?_)
  by_cases hn : n = 0
  · simp only [SB, hn, repeatedPartialY, sub_self, lpNorm_zero, ite_true, le_refl]
  · rw [ite_eq_right hn]
    exact lpNorm_tangentFibreOperator_factorCommutator_le a b um sa sb sum pb pum n A₀ (B 0) (A 0) Bn
      ha₀ (hb 0 (Nat.zero_le m)) (ha 0 (Nat.zero_le m)) hbn

/-- The nonzero coefficient indices in Leibniz's rule give a bound for the
local multiplier commutator. Every surviving term uses an input derivative
of total order strictly less than `m + n`. -/
theorem lpNorm_mixedPartial_mul_commutator_le (a u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (su : ContDiff ℝ ∞ u) (m n : ℕ) (A : ℕ → ℕ → ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) a z| ≤ A i j) :
    let μ := rectangleMeasure 1 1
    let bound (j i : ℕ) := ((m.choose i : ℝ) * (n.choose j : ℝ)) *
      (A i j * lpNorm (mixedPartial (m - i,n - j) u) 2 μ)
    lpNorm (mixedPartial (m,n) (a * u) - a * mixedPartial (m,n) u) 2 μ ≤
      (∑ i ∈ Finset.range m, bound 0 (i + 1)) +
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (m + 1), bound (j + 1) i := by
  intro μ bound
  let c (j i : ℕ) := (m.choose i : ℝ) * (n.choose j : ℝ)
  let U (j i : ℕ) := mixedPartial (m - i,n - j) u
  let M (j i : ℕ) := mixedPartial (i,j) a
  let term (j i : ℕ) := c j i • (M j i * U j i)
  let L := ∑ i ∈ Finset.range m, term 0 (i + 1)
  let R (j : ℕ) := ∑ i ∈ Finset.range (m + 1), term (j + 1) i
  have contM (j i : ℕ) : Continuous (M j i) := (mixedPartial_smooth _ _ sa).continuous
  have contU (j i : ℕ) : Continuous (U j i) := (mixedPartial_smooth _ _ su).continuous
  have mem (j i : ℕ) : MemLp (term j i) 2 μ :=
    (rectangle_continuous_memLp_two 1 1 _ ((contM j i).mul (contU j i))).const_smul _
  have tbound (j i : ℕ) (hi : i ≤ m) (hj : j ≤ n) : lpNorm (term j i) 2 μ ≤ bound j i := by
    have hb := ha i hi j hj
    have c0 : 0 ≤ c j i := by dsimp only [c]; positivity
    have a0 : 0 ≤ A i j := (abs_nonneg _).trans (hb (0,0)
      ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩)
    change lpNorm (c j i • (M j i * U j i)) 2 μ ≤ _
    rw [lpNorm_const_smul]
    change ‖c j i‖ * lpNorm (M j i * U j i) 2 μ ≤ _
    rw [Real.norm_of_nonneg c0]
    exact mul_le_mul_of_nonneg_left
      (tangent_multiplier_norm_rectangle_le 1 1 _ _ _ (contM j i) (contU j i) a0 hb) c0
  have decomp : mixedPartial (m,n) (a * u) - a * mixedPartial (m,n) u = L + ∑ j ∈ Finset.range n, R j := by
    funext z
    have expansion : mixedPartial (m,n) (a * u) z =
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1), term j i z := by
      change mixedPartial (m,n) (fun w => a w * u w) z = _
      simpa only [term, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc, c, U, M] using
        mixedPartial_product m n a u sa su z
    have base : term 0 0 z = a z * mixedPartial (m,n) u z := by
      simp [term, c, U, M, mixedPartial, repeatedPartialX, repeatedPartialY]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, L, R, Finset.sum_apply]
    rw [expansion, ← base, Finset.sum_range_succ']
    rw [Finset.sum_range_succ' (f := fun i => term 0 i z)]
    ring
  have memL : MemLp L 2 μ := memLp_finsetSum' _ fun i _ => mem 0 (i + 1)
  have memR (j : ℕ) : MemLp (R j) 2 μ := memLp_finsetSum' _ fun i _ => mem (j + 1) i
  rw [decomp]
  refine (lpNorm_add_le memL (by norm_num)).trans (add_le_add ?_ ?_)
  · exact (lpNorm_sum_le (fun i _ => mem 0 (i + 1)) (by norm_num)).trans <|
      Finset.sum_le_sum fun i hi => tbound 0 (i + 1) (Finset.mem_range.mp hi) (Nat.zero_le n)
  · refine (lpNorm_sum_le (fun j _ => memR j) (by norm_num)).trans (Finset.sum_le_sum fun j hj => ?_)
    exact (lpNorm_sum_le (fun i _ => mem (j + 1) i) (by norm_num)).trans <|
      Finset.sum_le_sum fun i hi => tbound (j + 1) i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (Finset.mem_range.mp hj)

end DufetelleMath.MathematicalFinance
