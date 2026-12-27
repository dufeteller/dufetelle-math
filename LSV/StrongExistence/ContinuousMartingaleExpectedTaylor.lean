/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ContinuousMartingaleTaylorRemainder
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor expansion in expectation for bounded continuous martingales. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

theorem taylor_quadratic_remainder_bound
    (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) {R C : ℝ}
    (hb : ∀ x ∈ Icc (-R) R, |iteratedDeriv 3 f x| ≤ C)
    {x y : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
    |f y - f x - deriv f x * (y - x) - deriv (deriv f) x / 2 * (y - x)^2| ≤ C / 6 * |y - x|^3 := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨z, hz, hzE⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) he hf.contDiffOn
  have hsub : uIcc x y ⊆ Icc (-R) R := by
    rw [uIcc, Icc_subset_Icc_iff (min_le_max)]
    exact ⟨le_min hx.1 hy.1, max_le hx.2 hy.2⟩
  have hpoly : taylorWithinEval f 2 (uIcc x y) x y =
      f x + deriv f x * (y - x) + deriv (deriv f) x / 2 * (y - x)^2 := by
    have hb (n : ℕ) (hn : n ≤ 3) : iteratedDerivWithin n f (uIcc x y) x = iteratedDeriv n f x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he) ((hf.of_le (by exact_mod_cast hn)).contDiffAt)
        left_mem_uIcc
    rw [taylorWithinEval_succ f 1 (uIcc x y) x y, taylorWithinEval_succ f 0 (uIcc x y) x y]
    simp only [taylorWithinEval, taylorWithin, taylorCoeffWithin, Nat.factorial_zero, Nat.cast_one]
    rw [hb 2 (by decide), hb 1 (by decide), iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    norm_num [smul_eq_mul, Nat.factorial]
    ring
  rw [hpoly] at hzE
  have hEt : f y - f x - deriv f x * (y - x) - deriv (deriv f) x / 2 * (y - x)^2 =
      iteratedDeriv 3 f z * (y - x)^3 / 6 := by
    norm_num [Nat.factorial] at hzE
    linarith only [hzE]
  rw [hEt, abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (6 : ℝ))]
  have h := mul_le_mul_of_nonneg_right (hb z (hsub (uIoo_subset_uIcc_self hz)))
    (pow_nonneg (abs_nonneg (y - x)) 3)
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (6 : ℝ))).trans_eq
  ring

private theorem integral_of_predictable_weight_mul_zero {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (s : ι) (W Z : Ω → ℝ)
    (hW : StronglyMeasurable[ℱ s] W) (hZ : Integrable Z μ)
    (hWZ : Integrable (fun ω => W ω * Z ω) μ)
    (hz : condExp (ℱ s) μ Z =ᵐ[μ] fun _ => 0) :
    (∫ ω, W ω * Z ω ∂μ) = 0 := by
  have h : condExp (ℱ s) μ (fun ω => W ω * Z ω) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hWZ hZ, hz] with ω hw hz
    change condExp (ℱ s) μ (fun z => W z * Z z) ω = W ω * condExp (ℱ s) μ Z ω at hw
    rw [hw, hz, mul_zero]
  simpa only [integral_condExp (ℱ.le s), integral_zero] using integral_congr_ae h

/-- The expected Taylor increments on a deterministic mesh converge to
one half of the weighted increments of the compensator. The remaining
limit is an ordinary integration problem against the compensator density. -/
theorem bounded_martingale_expected_weighted_clock_sums
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0 : ℝ) T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hA : Martingale (fun t ω => (M t ω)^2 - A t ω) ℱ μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (M · ω)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ R) (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1),
      deriv (deriv f) (M (τ n k) ω) * (A (τ n (k+1)) ω - A (τ n k) ω) / 2 ∂μ) atTop
      (𝓝 ((∫ ω, f (M t ω) ∂μ) - (∫ ω, f (M s ω) ∂μ))) := by
  intro τ
  have hτ (n : ℕ) : Monotone (τ n) := uniformIntervalSubdivision_monotone s t hst n
  have hMM (u) : Measurable (M u) := ((hM.stronglyMeasurable u).mono (ℱ.le u)).measurable
  have hM2 (u) : MemLp (M u) 2 μ := MemLp.of_bound (hMM u).aestronglyMeasurable R
    (hb.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω u))
  have hAi (u) : Integrable (A u) μ := by
    convert (hM2 u).integrable_sq.sub (hA.integrable u) using 1
    funext ω
    dsimp only [Pi.sub_apply]
    ring
  have hFi {g : ℝ → ℝ} (hg : Continuous g) (u : Icc (0 : ℝ) T) : Integrable (fun ω => g (M u ω)) μ := by
    obtain ⟨L, hL⟩ := (isCompact_Icc.image hg).isBounded.exists_norm_le
    refine (integrable_const L).mono' (hg.measurable.comp (hMM u)).aestronglyMeasurable ?_
    exact hb.mono (fun ω h => hL _ ⟨M u ω, abs_le.mp (h u), rfl⟩)
  have hf' : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hdf : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have hf'' : Continuous (deriv (deriv f)) :=
    hdf.continuous_deriv (by norm_num)
  have hprod {g : ℝ → ℝ} (hg : Continuous g) (u : Icc (0 : ℝ) T) {Z : Ω → ℝ}
      (hZ : Integrable Z μ) : Integrable (fun ω => g (M u ω) * Z ω) μ := by
    obtain ⟨L, hL⟩ := (isCompact_Icc.image hg).isBounded.exists_norm_le
    apply (hZ.norm.const_mul L).mono' ((hg.measurable.comp (hMM u)).aestronglyMeasurable.mul hZ.aestronglyMeasurable)
    filter_upwards [hb] with ω h
    change ‖g (M u ω) * Z ω‖ ≤ L * ‖Z ω‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hL _ ⟨M u ω, abs_le.mp (h u), rfl⟩) (norm_nonneg _)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).image
    (ContDiff.continuous_iteratedDeriv' 3 hf)).isBounded.exists_norm_le
  let E := fun (u v : Icc (0 : ℝ) T) ω => f (M v ω) - f (M u ω) -
    deriv f (M u ω) * (M v ω - M u ω) - deriv (deriv f) (M u ω) / 2 * (M v ω - M u ω)^2
  have hiE (u v) : Integrable (E u v) μ :=
    ((hFi hf.continuous v).sub (hFi hf.continuous u)).sub (hprod hf' u ((hM.integrable v).sub (hM.integrable u))) |>.sub
      (hprod (hf''.div_const 2) u ((hM2 v).sub (hM2 u)).integrable_sq)
  have hcell (u v : Icc (0 : ℝ) T) (huv : u ≤ v) : (∫ ω, E u v ω ∂μ) =
      (∫ ω, f (M v ω) ∂μ) - (∫ ω, f (M u ω) ∂μ) -
        ∫ ω, deriv (deriv f) (M u ω) * (A v ω - A u ω) / 2 ∂μ := by
    let X := fun ω => M v ω - M u ω
    let Y := fun ω => A v ω - A u ω
    let W := fun ω => deriv (deriv f) (M u ω) / 2
    have hXi : Integrable X μ := (hM.integrable v).sub (hM.integrable u)
    have hYi : Integrable Y μ := (hAi v).sub (hAi u)
    have hX2i : Integrable (fun ω => (X ω)^2) μ := ((hM2 v).sub (hM2 u)).integrable_sq
    have hfirst := integral_of_predictable_weight_mul_zero μ ℱ u (fun ω => deriv f (M u ω)) X
      (hf'.comp_stronglyMeasurable (hM.stronglyMeasurable u)) hXi (hprod hf' u hXi)
      (martingale_increment_condExp_zero μ ℱ M hM u v huv)
    have hsecond := integral_of_predictable_weight_mul_zero μ ℱ u W (fun ω => (X ω)^2 - Y ω)
      ((hf''.div_const 2).comp_stronglyMeasurable (hM.stronglyMeasurable u)) (hX2i.sub hYi)
      (hprod (hf''.div_const 2) u (hX2i.sub hYi))
      (martingale_quadratic_increment_condExp_zero μ ℱ M A hM hA hM2 u v huv)
    simp_rw [mul_sub] at hsecond
    rw [integral_sub (hprod (hf''.div_const 2) u hX2i) (hprod (hf''.div_const 2) u hYi)] at hsecond
    change (∫ ω, (f (M v ω) - f (M u ω)) - deriv f (M u ω) * X ω - W ω * (X ω)^2 ∂μ) = _
    have h₁ := integral_sub (((hFi hf.continuous v).sub (hFi hf.continuous u)).sub (hprod hf' u hXi))
      (hprod (hf''.div_const 2) u hX2i)
    have h₂ := integral_sub ((hFi hf.continuous v).sub (hFi hf.continuous u)) (hprod hf' u hXi)
    have h₃ := integral_sub (hFi hf.continuous v) (hFi hf.continuous u)
    simp only [Pi.sub_apply] at h₁ h₂ h₃
    change (∫ ω, (f (M v ω) - f (M u ω)) - deriv f (M u ω) * X ω -
      deriv (deriv f) (M u ω) / 2 * (X ω)^2 ∂μ) = _
    rw [h₁, h₂, h₃, hfirst, sub_zero, sub_eq_zero.mp hsecond]
    simp only [Y, div_mul_eq_mul_div]
  let err := fun n ω => ∑ k ∈ Finset.range (n+1), E (τ n k) (τ n (k+1)) ω
  have hsub (n : ℕ) : (∫ ω, err n ω ∂μ) = (∫ ω, f (M t ω) ∂μ) - (∫ ω, f (M s ω) ∂μ) -
      ∫ ω, ∑ k ∈ Finset.range (n+1),
        deriv (deriv f) (M (τ n k) ω) * (A (τ n (k+1)) ω - A (τ n k) ω) / 2 ∂μ := by
    have hwi (k : ℕ) : Integrable (fun ω => deriv (deriv f) (M (τ n k) ω) *
        (A (τ n (k+1)) ω - A (τ n k) ω) / 2) μ := by
      simpa only [div_mul_eq_mul_div, Pi.sub_apply] using hprod (hf''.div_const 2) (τ n k)
        ((hAi (τ n (k+1))).sub (hAi (τ n k)))
    unfold err
    rw [integral_finsetSum _ (fun k _ => hiE _ _), integral_finsetSum _ (fun k _ => hwi k)]
    simp_rw [hcell _ _ (hτ n (Nat.le_succ _))]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => ∫ ω, f (M (τ n k) ω) ∂μ) (n+1)]
    simp only [τ, uniformIntervalSubdivision_end, uniformIntervalSubdivision_zero]
  have hErr : Tendsto (fun n => ∫ ω, err n ω ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _
      (by simpa only [mul_zero] using (bounded_continuous_martingale_cubic_partitions μ ℱ M hM hc R hR hb s t hst).const_mul (C / 6))
    intro n
    calc
      _ ≤ ∫ ω, |err n ω| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (err n)
      _ ≤ ∫ ω, C / 6 * ∑ k ∈ Finset.range (n+1), |M (τ n (k+1)) ω - M (τ n k) ω|^3 ∂μ := by
        have hi (k : ℕ) : Integrable (fun ω => |M (τ n (k+1)) ω - M (τ n k) ω|^3) μ := by
          let Z := (M (τ n (k+1)) - M (τ n k))
          apply (integrable_const ((2 * R)^3)).mono'
            ((continuous_abs.measurable.comp ((hMM _).sub (hMM _))).pow_const 3).aestronglyMeasurable
          filter_upwards [hb] with ω hω
          change ‖|Z ω|^3‖ ≤ (2 * R)^3
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          apply pow_le_pow_left₀ (abs_nonneg _) _ 3
          exact (abs_sub (M (τ n (k+1)) ω) (M (τ n k) ω)).trans (by linarith [hω (τ n (k+1)), hω (τ n k)])
        refine integral_mono_ae (integrable_finsetSum _ (fun k _ => hiE _ _)).abs
          ((integrable_finsetSum _ (fun k _ => hi k)).const_mul _) ?_
        filter_upwards [hb] with ω hω
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun k _ => taylor_quadratic_remainder_bound f hf
          (fun x hx => by simpa only [Real.norm_eq_abs] using hC _ ⟨x, hx, rfl⟩)
          (abs_le.mp (hω _)) (abs_le.mp (hω _)))
      _ = _ := integral_const_mul _ _
  let Δ := (∫ ω, f (M t ω) ∂μ) - (∫ ω, f (M s ω) ∂μ)
  have hl := (tendsto_const_nhds (x := Δ)).sub hErr
  have he : (fun n => Δ - ∫ ω, err n ω ∂μ) = (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1),
      deriv (deriv f) (M (τ n k) ω) * (A (τ n (k+1)) ω - A (τ n k) ω) / 2 ∂μ) := by
    funext n
    rw [hsub n]
    dsimp only [Δ]
    ring
  rwa [he, sub_zero] at hl

end LSV
