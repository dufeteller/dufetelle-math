/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.QuadraticPartitionOrthogonality
import LSV.CharacteristicIteration
import LSV.UniformIntervalSubdivision
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Control of the Taylor remainder of a bounded continuous martingale,
using optional quadratic sums and no bound on the speed of its clock. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

private theorem condExp_mul_zero_of_predictable_weight {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (s : ι) (W Z : Ω → ℝ)
    (hW : StronglyMeasurable[ℱ s] W) (hZ : Integrable Z μ)
    (hWZ : Integrable (fun ω => W ω * Z ω) μ)
    (hz : condExp (ℱ s) μ Z =ᵐ[μ] fun _ => 0) :
    condExp (ℱ s) μ (fun ω => W ω * Z ω) =ᵐ[μ] fun _ => 0 := by
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hWZ hZ, hz] with ω hw hz
  change condExp (ℱ s) μ (fun z => W z * Z z) ω = W ω * condExp (ℱ s) μ Z ω at hw
  rw [hw, hz, mul_zero]

/-- The expected sum of the cubic absolute increments on the uniform mesh
vanishes. This holds for every bounded continuous martingale, even with a
bracket that has no deterministic Lipschitz bound in time. -/
theorem bounded_continuous_martingale_cubic_partitions
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0 : ℝ) T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (M · ω)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ R) (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1),
      |M (uniformIntervalSubdivision s t hst n (k+1)) ω -
        M (uniformIntervalSubdivision s t hst n k) ω|^3 ∂μ) atTop (𝓝 0) := by
  let τ := uniformIntervalSubdivision s t hst
  let X := fun n k ω => M (τ n (k+1)) ω - M (τ n k) ω
  let Y := fun n k ω => M (τ n k) ω * X n k ω
  let Q := fun n ω => ∑ k ∈ Finset.range (n+1), (X n k ω)^2
  let S := fun n ω => ∑ k ∈ Finset.range (n+1), Y n k ω
  let ε := fun n ω => ‖fun k : Fin (n+1) => X n k ω‖
  have hτ (n) : Monotone (τ n) := uniformIntervalSubdivision_monotone s t hst n
  have hXa (n k) : StronglyMeasurable[ℱ (τ n (k+1))] (X n k) :=
    (hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ n (Nat.le_succ k))))
  have hXm (n k) : Measurable (X n k) := ((hXa n k).mono (ℱ.le _)).measurable
  have hXb : ∀ᵐ ω ∂μ, ∀ n k, |X n k ω| ≤ 2 * R := hb.mono (fun ω hω n k =>
    (abs_sub _ _).trans (by linarith [hω (τ n (k+1)), hω (τ n k)]))
  have hX2 (n k) : MemLp (X n k) 2 μ := MemLp.of_bound (hXm _ _).aestronglyMeasurable (2 * R)
    (hXb.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω n k))
  have hYa (n k) : StronglyMeasurable[ℱ (τ n (k+1))] (Y n k) :=
    ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ n (Nat.le_succ k)))).mul (hXa n k)
  have hY2 (n k) : MemLp (Y n k) 2 μ := MemLp.of_bound ((hYa _ _).mono (ℱ.le _)).aestronglyMeasurable
    (R * (2 * R)) (by
      filter_upwards [hb, hXb] with ω hm hx
      change ‖M (τ n k) ω * X n k ω‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hm _) (hx _ _) (abs_nonneg _) hR)
  have hz (n k) := martingale_increment_condExp_zero μ ℱ M hM (τ n k) (τ n (k+1)) (hτ n (Nat.le_succ k))
  have hYz (n k) := condExp_mul_zero_of_predictable_weight μ ℱ (τ n k) (M (τ n k)) (X n k)
    (hM.stronglyMeasurable _) ((hX2 n k).integrable (by norm_num)) ((hY2 n k).integrable (by norm_num)) (hz n k)
  have hQnonneg (n ω) : 0 ≤ Q n ω := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQmean (n : ℕ) : (∫ ω, Q n ω ∂μ) ≤ (2 * R)^2 := by
    have ho := conditional_zero_partition_orthogonal μ ℱ (τ n) (hτ n) (X n) (n+1)
      (fun k _ => hX2 n k) (fun k _ => hXa n k) (fun k _ => hz n k)
    have he : (fun ω => ∑ k ∈ Finset.range (n+1), X n k ω) = fun ω => M t ω - M s ω := by
      funext ω
      rw [show (∑ k ∈ Finset.range (n+1), X n k ω) = _ from
        Finset.sum_range_sub (fun k => M (τ n k) ω) (n+1)]
      simp only [τ, uniformIntervalSubdivision_end, uniformIntervalSubdivision_zero]
    unfold Q
    rw [integral_finsetSum _ (fun k _ => (hX2 n k).integrable_sq),
      ← integral_sq_sum_of_orthogonal μ (X n) (n+1) (fun k _ => hX2 n k) ho]
    simp_rw [congrFun he]
    have hMt (u) : MemLp (M u) 2 μ := MemLp.of_bound
      ((hM.stronglyMeasurable u).mono (ℱ.le _)).aestronglyMeasurable R
      (hb.mono (fun ω hw => by simpa only [Real.norm_eq_abs] using hw u))
    refine (integral_mono_ae ((hMt t).sub (hMt s)).integrable_sq (integrable_const ((2 * R)^2)) ?_).trans_eq ?_
    · filter_upwards [hb] with ω hw
      have hx := (abs_sub (M t ω) (M s ω)).trans (by linarith [hw t, hw s] : _ ≤ 2 * R)
      simpa only [Pi.sub_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    · simp
  have hSsq (n : ℕ) : Integrable (fun ω => (S n ω)^2) μ :=
    (memLp_finsetSum _ (fun k _ => hY2 n k)).integrable_sq
  have hSmean (n : ℕ) : (∫ ω, (S n ω)^2 ∂μ) ≤ R^2 * (2 * R)^2 := by
    have ho := conditional_zero_partition_orthogonal μ ℱ (τ n) (hτ n) (Y n) (n+1)
      (fun k _ => hY2 n k) (fun k _ => hYa n k) (fun k _ => hYz n k)
    calc
      _ = ∑ k ∈ Finset.range (n+1), ∫ ω, (Y n k ω)^2 ∂μ :=
        integral_sq_sum_of_orthogonal μ (Y n) (n+1) (fun k _ => hY2 n k) ho
      _ ≤ ∑ k ∈ Finset.range (n+1), ∫ ω, R^2 * (X n k ω)^2 ∂μ := by
        apply Finset.sum_le_sum
        intro k hk
        refine integral_mono_ae (hY2 n k).integrable_sq ((hX2 n k).integrable_sq.const_mul _) ?_
        filter_upwards [hb] with ω hw
        dsimp only [Y]
        rw [mul_pow]
        have h := pow_le_pow_left₀ (abs_nonneg _) (hw (τ n k)) 2
        rw [sq_abs] at h
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = R^2 * (∫ ω, Q n ω ∂μ) := by
        simp_rw [integral_const_mul]
        rw [← Finset.mul_sum, show (∫ ω, Q n ω ∂μ) = _ from
          integral_finsetSum _ (fun k _ => (hX2 n k).integrable_sq)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hQmean n) (sq_nonneg _)
  have hQ2 (n : ℕ) : MemLp (Q n) 2 μ := by
    apply memLp_finsetSum
    intro k hk
    apply MemLp.of_bound ((hXm n k).pow_const 2).aestronglyMeasurable ((2 * R)^2)
    exact hXb.mono (fun ω hx => by
      rw [Real.norm_of_nonneg (sq_nonneg (X n k ω))]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx n k) 2)
  have hQ2mean (n : ℕ) : (∫ ω, (Q n ω)^2 ∂μ) ≤ 40 * R^4 := by
    have he (ω : Ω) : Q n ω = (M t ω)^2 - (M s ω)^2 - 2 * S n ω := by
      have hterm (k : ℕ) : (X n k ω)^2 + 2 * Y n k ω =
          (M (τ n (k+1)) ω)^2 - (M (τ n k) ω)^2 := by dsimp [X, Y]; ring
      have hh := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.range (n+1)) => hterm k)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_range_sub (fun k => (M (τ n k) ω)^2) (n+1)] at hh
      simp only [τ, uniformIntervalSubdivision_end, uniformIntervalSubdivision_zero] at hh
      exact eq_sub_of_add_eq hh
    calc
      _ ≤ ∫ ω, 8 * R^4 + 8 * (S n ω)^2 ∂μ := by
        refine integral_mono_ae (hQ2 n).integrable_sq ((integrable_const _).add ((hSsq n).const_mul _)) ?_
        filter_upwards [hb] with ω hw
        have ht := pow_le_pow_left₀ (abs_nonneg _) (hw t) 2
        have hs := pow_le_pow_left₀ (abs_nonneg _) (hw s) 2
        rw [sq_abs] at ht hs
        have hA : |(M t ω)^2 - (M s ω)^2| ≤ 2 * R^2 := by
          apply abs_le.mpr
          constructor <;> nlinarith only [ht, hs, sq_nonneg (M t ω), sq_nonneg (M s ω), sq_nonneg R]
        have hh := pow_le_pow_left₀ (abs_nonneg _) hA 2
        rw [sq_abs] at hh
        rw [he]
        nlinarith only [hh, sq_nonneg ((M t ω)^2 - (M s ω)^2 + 2 * S n ω)]
      _ = 8 * R^4 + 8 * (∫ ω, (S n ω)^2 ∂μ) := by
        rw [integral_add (integrable_const _) ((hSsq n).const_mul _)]
        simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ _ := by nlinarith only [hSmean n]
  have hεm (n : ℕ) : Measurable (ε n) := (Measurable.of_eval fun k : Fin (n+1) => hXm n k).norm
  have hεb (n : ℕ) : ∀ᵐ ω ∂μ, ‖ε n ω‖ ≤ 2 * R := hXb.mono (fun ω hω => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k => by simpa only [Real.norm_eq_abs] using hω n k))
  have hεlim : ∀ᵐ ω ∂μ, Tendsto (fun n => ε n ω) atTop (𝓝 0) := by
    filter_upwards [hc] with ω hω
    have hu := CompactSpace.uniformContinuous_of_continuous hω
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨a, ha, hua⟩ := Metric.uniformContinuous_iff.mp hu e he
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (uniform_mesh_tendsto_zero (t.1-s.1)) a ha
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    apply (pi_norm_lt_iff he).mpr
    intro k
    have hdist : dist (τ n (k+1)) (τ n k) < a := by
      change |(τ n (k+1)).1-(τ n k).1| < a
      rw [uniformIntervalSubdivision_cell s t hst n k k.2]
      simpa only [Real.dist_eq, sub_zero] using hN n hn
    simpa only [X, Real.norm_eq_abs, Real.dist_eq] using hua hdist
  have hε2 (n : ℕ) : MemLp (ε n) 2 μ := MemLp.of_bound (hεm n).aestronglyMeasurable _ (hεb n)
  have hεmean : Tendsto (fun n => ∫ ω, (ε n ω)^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (fun _ => (2 * R)^2) (fun n => ((hεm n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => (hεb n).mono (fun ω hw => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) hw 2))
      (hεlim.mono (fun ω hw => by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hw.pow 2))
    simpa only [integral_zero] using h
  have hbound (n : ℕ) : (∫ ω, ∑ k ∈ Finset.range (n+1), |X n k ω|^3 ∂μ) ≤
      Real.sqrt (∫ ω, (ε n ω)^2 ∂μ) * Real.sqrt (40 * R^4) := by
    calc
      _ ≤ ∫ ω, ε n ω * Q n ω ∂μ := by
        have hi (k : ℕ) : Integrable (fun ω => |X n k ω|^3) μ := by
          apply ((hX2 n k).integrable_sq.const_mul (2 * R)).mono'
            ((continuous_abs.measurable.comp (hXm n k)).pow_const 3).aestronglyMeasurable
          filter_upwards [hXb] with ω hx
          change ‖|X n k ω|^3‖ ≤ 2 * R * (X n k ω)^2
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), pow_succ, sq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hx n k) (sq_nonneg _)
        refine integral_mono_ae (integrable_finsetSum _ (fun k _ => hi k)) ((hε2 n).integrable_mul (hQ2 n)) ?_
        apply ae_of_all
        intro ω
        dsimp only [Q]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        rw [pow_succ, sq_abs, mul_comm ((X n k ω)^2)]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin (n+1) => X n j ω) ⟨k, Finset.mem_range.mp hk⟩
      _ ≤ Real.sqrt (∫ ω, (ε n ω)^2 ∂μ) * Real.sqrt (∫ ω, (Q n ω)^2 ∂μ) := by
        have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
        have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ (fun ω => norm_nonneg (fun k : Fin (n+1) => X n k ω)))
          (ae_of_all _ (hQnonneg n)) (htwo ▸ hε2 n) (htwo ▸ hQ2 n)
        simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQ2mean n)) (Real.sqrt_nonneg _)
  exact squeeze_zero (fun n => integral_nonneg (fun ω => Finset.sum_nonneg (fun k _ => pow_nonneg (abs_nonneg _) _)))
    hbound (by simpa only [Real.sqrt_zero, zero_mul] using hεmean.sqrt.mul_const (Real.sqrt (40 * R^4)))

end LSV
