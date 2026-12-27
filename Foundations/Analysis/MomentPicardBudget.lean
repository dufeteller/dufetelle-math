/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Finite Picard truncations for polynomial moment propagation. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The finite Picard truncations can be polynomials even when the
actual moment path has no convergent infinite Taylor expansion. -/
noncomputable def momentPicard (A : ℝ → ι → ι → E →L[ℝ] E) (H : ℝ) (initial : ι → E) :
    ℕ → ι → ℝ → E
  | 0, _, _ => 0
  | n+1, i, t => initial i + H • ∫ v in (0:ℝ)..t, ∑ j, A v i j (momentPicard A H initial n j v)

omit [CompleteSpace E] in
/-- The first iterate is the order-zero truncation in the manuscript. -/
theorem momentPicard_one (A : ℝ → ι → ι → E →L[ℝ] E) (H : ℝ) (initial : ι → E)
    (i : ι) (t : ℝ) : momentPicard A H initial 1 i t = initial i := by
  simp [momentPicard]

/-- Rowwise bounds for the remaining ordered integrals. -/
noncomputable def momentPicardBudget (bound : ι → ι → ℝ) (H : ℝ) (moment : ι → ℝ) :
    ℕ → ι → ℝ
  | 0, i => moment i
  | n+1, i => H/(n+1) * ∑ j, bound i j * momentPicardBudget bound H moment n j

theorem continuous_momentPicard
    (A : ℝ → ι → ι → E →L[ℝ] E) (H : ℝ) (initial : ι → E)
    (hA : ∀ i j, Continuous (fun t => A t i j)) (n : ℕ) (i : ι) :
    Continuous (momentPicard A H initial n i) := by
  induction n generalizing i with
  | zero => exact continuous_const
  | succ n ih =>
      have hc : Continuous (fun t => ∑ j, A t i j (momentPicard A H initial n j t)) :=
        continuous_finsetSum _ (fun j _ => (hA i j).clm_apply (ih j))
      have hp : Continuous (fun t => ∫ v in (0:ℝ)..t, ∑ j, A v i j (momentPicard A H initial n j v)) :=
        continuous_iff_continuousAt.mpr fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
      exact continuous_const.add (continuous_const.smul hp)

/-- The exact Volterra equation yields the finite ordered-integral
budget. At order `n` the remaining moment stays inside the last
integral. The proof requires no convergence assumption as `n` grows. -/
theorem norm_moment_sub_picard_le
    (A : ℝ → ι → ι → E →L[ℝ] E) (H : ℝ) (initial : ι → E)
    (moment : ι → ℝ → E) (bound : ι → ι → ℝ) (U : ι → ℝ)
    (hH : 0 ≤ H) (hA : ∀ i j, Continuous (fun t => A t i j))
    (hMoment : ∀ i, Continuous (moment i))
    (hBound : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, ‖A t i j‖ ≤ bound i j)
    (hStart : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ‖moment i t‖ ≤ U i)
    (hEq : ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      moment i t = initial i + H • ∫ v in (0:ℝ)..t, ∑ j, A v i j (moment j v))
    (n : ℕ) (i : ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖moment i t-momentPicard A H initial n i t‖ ≤ momentPicardBudget bound H U n i * t^n := by
  induction n generalizing i t with
  | zero => simpa only [momentPicard,momentPicardBudget,pow_zero,mul_one,sub_zero] using hStart t ht i
  | succ n ih =>
    let R := momentPicardBudget bound H U n
    let diff := fun v => ∑ j, A v i j (moment j v-momentPicard A H initial n j v)
    let L := ∑ j, bound i j*R j
    have hCont : Continuous diff := by
      apply continuous_finsetSum
      intro j hj
      exact (hA i j).clm_apply ((hMoment j).sub (continuous_momentPicard A H initial hA n j))
    have hBounded (v : ℝ) (hv : v ∈ Icc 0 t) : ‖diff v‖ ≤ L*v^n := by
      have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans ht.2⟩
      calc
        _ ≤ ∑ j, ‖A v i j (moment j v-momentPicard A H initial n j v)‖ := norm_sum_le _ _
        _ ≤ ∑ j, bound i j*(R j*v^n) := Finset.sum_le_sum fun j _ => by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          exact mul_le_mul (hBound v hv' i j) (ih j hv') (norm_nonneg _)
            ((norm_nonneg _).trans (hBound v hv' i j))
        _ = _ := by simp only [L,Finset.sum_mul,mul_assoc]
    have hInt₀ : IntervalIntegrable (fun v => ∑ j, A v i j (moment j v)) volume 0 t :=
      (continuous_finsetSum _ (fun j _ => (hA i j).clm_apply (hMoment j))).intervalIntegrable _ _
    have hInt₁ : IntervalIntegrable
        (fun v => ∑ j, A v i j (momentPicard A H initial n j v)) volume 0 t :=
      (continuous_finsetSum _ (fun j _ =>
        (hA i j).clm_apply (continuous_momentPicard A H initial hA n j))).intervalIntegrable _ _
    have hDiff : moment i t-momentPicard A H initial (n+1) i t =
        H • ∫ v in (0:ℝ)..t, diff v := by
      rw [momentPicard]
      conv_lhs => lhs; rw [hEq t ht i]
      rw [add_sub_add_left_eq_sub,← smul_sub,← intervalIntegral.integral_sub hInt₀ hInt₁]
      simp only [diff,map_sub,Finset.sum_sub_distrib]
    rw [hDiff,norm_smul,Real.norm_of_nonneg hH,momentPicardBudget]
    calc
      _ ≤ H*(∫ v in (0:ℝ)..t, ‖diff v‖) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1) hH
      _ ≤ H*(∫ v in (0:ℝ)..t, L*v^n) := by
        apply mul_le_mul_of_nonneg_left _ hH
        exact intervalIntegral.integral_mono_on ht.1 (hCont.norm.intervalIntegrable _ _)
          ((show Continuous (fun v : ℝ => L*v^n) by fun_prop).intervalIntegrable _ _) hBounded
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
        change H*(L*(t^(n+1)/((n:ℝ)+1))) = H/((n:ℝ)+1)*L*t^(n+1)
        ring

end DufetelleMath.Analysis
