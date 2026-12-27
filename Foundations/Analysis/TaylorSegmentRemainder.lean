/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Taylor bounds with the factorial constants along a segment. -/

open Set MeasureTheory
open scoped Interval Topology Nat

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The order `n` Taylor polynomial along a segment has remainder at most
`M * ‖v‖^(n+1) / (n+1) !` when the next derivative is bounded by `M` there. -/
theorem norm_taylor_segment_remainder_le {f : E → F} {s : Set E} (hs : IsOpen s)
    {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f s) (x v : E)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ s) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n+1) f (x + t • v)‖ ≤ M) :
    ‖f (x+v) - ∑ k ∈ Finset.range (n+1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => v)‖ ≤
      M * ‖v‖^(n+1) / ((n+1) ! : ℝ) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let V := (fun z : E => x+z) ⁻¹' s
  let g (z : E) := f (x+z)
  let u := g ∘ L
  have hV : IsOpen V := hs.preimage (by fun_prop)
  have hL : ∀ t : ℝ, L t = t • v := by intro t; rfl
  have hg : ContDiffOn ℝ (n+1 : ℕ) g V := by
    intro z hz
    exact ((hf _ hz).contDiffAt (hs.mem_nhds hz)).comp_contDiffWithinAt z (by fun_prop)
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ L ⁻¹' V := by
    intro t ht
    exact show x + L t ∈ s by rw [hL]; exact hseg t ht
  have hpre : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have hu := hg.comp_continuousLinearMap L
  have huI : ContDiffOn ℝ (n+1 : ℕ) u (Icc 0 1) := hu.mono hseg'
  have hdiff : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdu {k : ℕ} (hk : k ≤ n+1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k u (Icc 0 1) t = iteratedFDeriv ℝ k f (x+t • v) (fun _ => v) := by
    have hk' : (k : WithTop ℕ∞) ≤ (n+1 : ℕ) := by exact_mod_cast hk
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff
      ((hu.of_le hk' t (hseg' t ht)).contDiffAt (hpre.mem_nhds (hseg' t ht))) ht, iteratedDeriv]
    have he := L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn hpre.uniqueDiffOn
      (hseg' t ht) hk'
    rw [iteratedFDerivWithin_of_isOpen _ hpre (hseg' t ht),
      iteratedFDerivWithin_of_isOpen _ hV (hseg' t ht)] at he
    rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp [g, iteratedFDeriv_comp_add_left, hL]
  have hTaylor : taylorWithinEval u n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n+1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => v) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hdu (Nat.le_of_lt (Finset.mem_range.mp hk)) ⟨le_rfl, zero_le_one⟩]
    simp
  have hEnd : u 1 = f (x+v) := by simp [u, g, hL]
  have hr := taylor_integral_remainder (x₀ := 0) (x := 1)
    (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using huI)
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), hTaylor, hEnd] at hr
  rw [hr]
  let K := M * ‖v‖^(n+1)
  have hw : IntervalIntegrable (fun t : ℝ => K * ((1-t)^n / (n ! : ℝ))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hw).trans_eq ?_
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have ht₀ : t ≤ 1 := ht.2
    rw [hdu le_rfl ht', norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (1-t)^n / (n ! : ℝ)),
      mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ((iteratedFDeriv ℝ (n+1) f (x+t • v)).le_opNorm _).trans
      (by simpa [K] using mul_le_mul_of_nonneg_right (hM t ht') (pow_nonneg (norm_nonneg v) (n+1)))
  · change (∫ t in (0:ℝ)..1, K * ((1-t)^n / (n ! : ℝ))) = K / ((n+1) ! : ℝ)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t^n) 1,
      sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
      Nat.factorial_succ, Nat.cast_mul]
    simp only [div_div, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]

/-- The first-order Taylor remainder is bounded by one half of the segment Hessian bound
multiplied by the squared increment norm. -/
theorem norm_first_order_taylor_segment_remainder_le {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) (x v : E)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ s) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • v)‖ ≤ M) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖^2 / 2 := by
  have h := norm_taylor_segment_remainder_le (n := 1) hs (by simpa using hf) x v hseg hM
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rwa [← sub_sub] at h

/-- The second-order Taylor remainder is bounded by one sixth of the segment third-derivative
bound multiplied by the cubed increment norm. -/
theorem norm_second_order_taylor_segment_remainder_le {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) (x v : E)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ s) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ ≤ M) :
    ‖f (x+v) - f x - fderiv ℝ f x v - (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f x (fun _ => v)‖ ≤
      M * ‖v‖^3 / 6 := by
  have h := norm_taylor_segment_remainder_le (n := 2) hs (by simpa using hf) x v hseg hM
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rwa [← sub_sub, ← sub_sub] at h

/-- Derivative bounds on an analytic branch give the first and second Taylor estimates
on each segment contained in its open domain. -/
theorem analyticOnNhd_taylor_segment_remainders {u : E → F} {s : Set E} (hs : IsOpen s)
    (hu : AnalyticOnNhd ℝ u s) (x v : E)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ s) {U₂ U₃ : ℝ}
    (h₂ : ∀ e ∈ s, ‖iteratedFDeriv ℝ 2 u e‖ ≤ U₂)
    (h₃ : ∀ e ∈ s, ‖iteratedFDeriv ℝ 3 u e‖ ≤ U₃) :
    ‖u (x+v) - u x - fderiv ℝ u x v‖ ≤ U₂ * ‖v‖^2 / 2 ∧
      ‖u (x+v) - u x - fderiv ℝ u x v - (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 u x (fun _ => v)‖ ≤
        U₃ * ‖v‖^3 / 6 := by
  have hC : ContDiffOn ℝ 3 u s := hu.contDiffOn hs.uniqueDiffOn
  exact ⟨norm_first_order_taylor_segment_remainder_le hs (hC.of_le (by decide)) x v hseg (fun t ht => h₂ _ (hseg t ht)),
    norm_second_order_taylor_segment_remainder_le hs hC x v hseg (fun t ht => h₃ _ (hseg t ht))⟩

end DufetelleMath.Analysis
