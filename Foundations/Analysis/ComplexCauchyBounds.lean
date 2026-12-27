/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Cauchy estimates for successive Fréchet derivatives on balls in complex normed spaces. -/

open Filter Metric Set
open scoped Topology

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem norm_fderiv_le_of_complexBall {f : E → F} {R M r : ℝ} {x : E}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ y ∈ ball 0 R, ‖f y‖ ≤ M)
    (hM₀ : 0 ≤ M) (hr : 0 < r) (hx : ‖x‖ + r < R) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hM₀ hr.le)
  intro v hv
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let line (z : ℂ) := x + L z
  have hline (z : ℂ) : HasFDerivAt line L z := L.hasFDerivAt.const_add x
  let δ := r / ‖v‖
  have hv₀ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hδ : 0 < δ := div_pos hr hv₀
  have hmaps : MapsTo line (closedBall 0 δ) (ball 0 R) := by
    intro z hz
    have hb : ‖z‖ ≤ δ := by simpa [mem_closedBall, dist_zero_right] using hz
    apply mem_ball_zero_iff.mpr
    calc
      ‖line z‖ ≤ ‖x‖ + ‖z‖ * ‖v‖ := by
        simpa [line, L, norm_smul] using norm_add_le x (z • v)
      _ ≤ ‖x‖ + r := by
        exact add_le_add le_rfl
          ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (div_mul_cancel₀ _ hv))
      _ < R := hx
  have hx' : x ∈ ball (0 : E) R := mem_ball_zero_iff.mpr (by linarith)
  have hslice : DifferentiableOn ℂ (f ∘ line) (closedBall 0 δ) :=
    hf.comp (fun z _ => (hline z).differentiableAt.differentiableWithinAt) hmaps
  have heq : deriv (f ∘ line) (0 : ℂ) = fderiv ℂ f x v := by
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds hx')).hasFDerivAt
    have hline₀ : line 0 = x := by simp [line]
    have hd₀ : HasFDerivAt f (fderiv ℂ f x) (line 0) := by rwa [hline₀]
    have he := hd₀.comp (0 : ℂ) (hline 0)
    simpa [L] using he.hasDerivAt.deriv
  have hcl := hslice.diffContOnCl_ball (Subset.rfl : closedBall (0 : ℂ) δ ⊆ closedBall 0 δ)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hcl
    (fun z hz => hM _ (hmaps (sphere_subset_closedBall hz)))
  rw [← heq]
  exact hc.trans_eq (by simp [δ, div_div_eq_mul_div, div_mul_eq_mul_div])

private theorem norm_iteratedFDeriv_le_of_complexBall_slack {f : E → F} {R M : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hM : ∀ y ∈ ball 0 R, ‖f y‖ ≤ M)
    (hM₀ : 0 ≤ M) (n : ℕ) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : ‖x‖ + n * r < R) : ‖iteratedFDeriv ℂ n f x‖ ≤ M / r ^ n := by
  induction n generalizing x with
  | zero =>
    simpa using hM x (mem_ball_zero_iff.mpr (by simpa using hx))
  | succ n ih =>
    have hsub : ball (0 : E) (R - n * r) ⊆ ball 0 R :=
      ball_subset_ball (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hr.le))
    have hR : ‖x‖ + r < R - n * r := by push_cast at hx; linarith
    rw [← norm_fderiv_iteratedFDeriv]
    have hb := norm_fderiv_le_of_complexBall ((hf.iteratedFDeriv_of_isOpen isOpen_ball n).mono hsub).differentiableOn
      (fun y hy => ih (by have := mem_ball_zero_iff.mp hy; linarith))
      (div_nonneg hM₀ (pow_nonneg hr.le _)) hr hR
    simpa [pow_succ, div_div] using hb

/-- On the closed half-ball of a complex analytic map bounded by `M`, the operator norm of
its `n`-th Fréchet derivative is at most `(2n/R)^n M`. Each derivative uses the same share
of the radius and Cauchy's estimate on an affine complex line. -/
theorem norm_iteratedFDeriv_le_of_complexBall {f : E → F} {R M : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ y ∈ ball 0 R, ‖f y‖ ≤ M) {n : ℕ} (hn : 0 < n)
    {x : E} (hx : ‖x‖ ≤ R / 2) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ (2 * n / R) ^ n * M := by
  have hM₀ := (norm_nonneg (f 0)).trans (hM 0 (mem_ball_self hR))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := R / (2 * n)
  have hr : 0 < r := div_pos hR (mul_pos two_pos hn')
  have hrn : (n : ℝ) * r = R / 2 := by dsimp [r]; field_simp
  have := right_nhdsWithin_Ioo_neBot hr
  have hc : ContinuousAt (fun t : ℝ => M / t ^ n) r :=
    continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ hr.ne')
  have hb : ‖iteratedFDeriv ℂ n f x‖ ≤ M / r ^ n := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioo 0 r))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_iteratedFDeriv_le_of_complexBall_slack hf hM hM₀ n ht.1
      (by linarith [mul_lt_mul_of_pos_left ht.2 hn'])
  exact hb.trans_eq (by dsimp [r]; rw [div_eq_mul_inv, ← inv_pow, inv_div, mul_comm])

/-- Cauchy's norm bound at an interior point uses its full remaining
radius. -/
theorem norm_iteratedFDeriv_le_of_complexBall_remaining {f : E → F} {R M : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hM : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    {n : ℕ} (hn : 0 < n) {x : E} (hx : ‖x‖ < R) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ (n / (R-‖x‖))^n * M := by
  have hM₀ := (norm_nonneg (f x)).trans (hM x (mem_ball_zero_iff.mpr hx))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := (R-‖x‖)/n
  have hr : 0 < r := div_pos (sub_pos.mpr hx) hn'
  have hrn : (n : ℝ)*r = R-‖x‖ := by dsimp [r]; field_simp
  have := right_nhdsWithin_Ioo_neBot hr
  have hc : ContinuousAt (fun t : ℝ => M/t^n) r :=
    continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ hr.ne')
  have hb : ‖iteratedFDeriv ℂ n f x‖ ≤ M/r^n := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioo 0 r))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact norm_iteratedFDeriv_le_of_complexBall_slack hf hM hM₀ n hs.1
      (by linarith [mul_lt_mul_of_pos_left hs.2 hn'])
  exact hb.trans_eq (by dsimp [r]; rw [div_eq_mul_inv, ← inv_pow, inv_div, mul_comm])

section RealRestriction

variable {X Y E' F' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E']
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F'] [IsScalarTower ℝ ℂ F']
  [CompleteSpace F']

/-- On an isometrically embedded real slice, an analytic extension bounds the real operator
norm of every iterated derivative. -/
theorem norm_iteratedFDeriv_le_of_complex_extension
    {f : X → Y} {g : E' → F'} (i : X →ₗᵢ[ℝ] E') (k : Y →ₗᵢ[ℝ] F')
    {u : Set E'} (hu : IsOpen u) (hg : AnalyticOnNhd ℂ g u)
    (he : EqOn (g ∘ i) (k ∘ f) (i ⁻¹' u)) {x : X} (hx : i x ∈ u)
    (n : ℕ) (hf : ContDiffAt ℝ n f x) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ‖iteratedFDeriv ℂ n g (i x)‖ := by
  have hopen : IsOpen (i ⁻¹' u) := i.continuous.isOpen_preimage _ hu
  have hgC (y : E') (hy : y ∈ u) : ContDiffAt ℂ n g y := (hg y hy).contDiffAt
  have hgR : ContDiffOn ℝ n g u := fun y hy => ((hg y hy).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  have hh := i.toContinuousLinearMap.iteratedFDerivWithin_comp_right hgR hu.uniqueDiffOn
    hopen.uniqueDiffOn (x := x) hx le_rfl
  have heq := iteratedFDerivWithin_congr (𝕜 := ℝ) he hx n
  rw [iteratedFDerivWithin_of_isOpen n hopen hx, iteratedFDerivWithin_of_isOpen n hopen hx] at heq
  change iteratedFDerivWithin ℝ n (g ∘ i) (i ⁻¹' u) x =
    (iteratedFDerivWithin ℝ n g u (i x)).compContinuousLinearMap (fun _ => i.toContinuousLinearMap) at hh
  rw [iteratedFDerivWithin_of_isOpen n hopen hx, iteratedFDerivWithin_of_isOpen n hu hx] at hh
  have hc := (hgC (i x) hx).restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  change (iteratedFDeriv ℂ n g (i x)).restrictScalars ℝ = iteratedFDeriv ℝ n g (i x) at hc
  rw [← hc] at hh
  rw [← k.norm_iteratedFDeriv_comp_left hf le_rfl, ← heq, hh]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_restrictScalars]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => i.norm_toContinuousLinearMap_le)

end RealRestriction

end DufetelleMath.Analysis
