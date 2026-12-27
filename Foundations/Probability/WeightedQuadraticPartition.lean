/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.QuadraticPartitionOrthogonality

/-! Quadratic sums with bounded weights measurable at the left endpoint. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV

/-- The error in replacing weighted squares of martingale increments by the
weighted increments of their compensator is controlled in mean square.
Only the errors from the same partition cell contribute. -/
theorem weighted_quadratic_partition_error {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2 - A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ)
    (τ : ℕ → ι) (hτ : Monotone τ) (N : ℕ)
    (W : ℕ → Ω → ℝ) (hW : ∀ k < N, StronglyMeasurable[ℱ (τ k)] (W k))
    (L : ℝ) (hb : ∀ k < N, ∀ᵐ ω ∂μ, |W k ω| ≤ L)
    (C D : ℕ → ℝ)
    (hfour : ∀ k < N, Integrable (fun ω => (M (τ (k+1)) ω - M (τ k) ω)^4) μ ∧
      (∫ ω, (M (τ (k+1)) ω - M (τ k) ω)^4 ∂μ) ≤ C k)
    (hclock : ∀ k < N, ∀ᵐ ω ∂μ, |A (τ (k+1)) ω - A (τ k) ω| ≤ D k) :
    (∫ ω, (∑ k ∈ Finset.range N, W k ω *
      ((M (τ (k+1)) ω - M (τ k) ω)^2 - (A (τ (k+1)) ω - A (τ k) ω)))^2 ∂μ) ≤
      2 * L^2 * ∑ k ∈ Finset.range N, (C k + (D k)^2) := by
  let Δ := fun (k : ℕ) ω => M (τ (k+1)) ω - M (τ k) ω
  let Γ := fun (k : ℕ) ω => A (τ (k+1)) ω - A (τ k) ω
  let R := fun k ω => (Δ k ω)^2 - Γ k ω
  let G := fun k ω => W k ω * R k ω
  have hAa (t) : StronglyMeasurable[ℱ t] (A t) := by
    convert ((hM.stronglyAdapted t).pow 2).sub (hQ.stronglyAdapted t) using 1
    funext ω
    dsimp only [Pi.pow_apply, Pi.sub_apply]
    ring
  have hRa (k : ℕ) : StronglyMeasurable[ℱ (τ (k+1))] (R k) := by
    have hstep := ℱ.mono (hτ (Nat.le_succ k))
    exact (((hM.stronglyAdapted _).sub ((hM.stronglyAdapted _).mono hstep)).pow 2).sub
      ((hAa _).sub ((hAa _).mono hstep))
  have hGa (k : ℕ) (hk : k < N) : StronglyMeasurable[ℱ (τ (k+1))] (G k) :=
    ((hW k hk).mono (ℱ.mono (hτ (Nat.le_succ k)))).mul (hRa k)
  have he (k : ℕ) (hk : k < N) : ∀ᵐ ω ∂μ,
      (R k ω)^2 ≤ 2 * ((Δ k ω)^4 + (D k)^2) := by
    filter_upwards [hclock k hk] with ω hw
    have hΓ := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hΓ
    change ((Δ k ω)^2 - Γ k ω)^2 ≤ _
    nlinarith only [hΓ, sq_nonneg ((Δ k ω)^2 + Γ k ω)]
  have he' (k : ℕ) (hk : k < N) : ∀ᵐ ω ∂μ,
      (G k ω)^2 ≤ 2 * L^2 * ((Δ k ω)^4 + (D k)^2) := by
    filter_upwards [he k hk, hb k hk] with ω he hw
    have hw' := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hw'
    change (W k ω * R k ω)^2 ≤ _
    rw [mul_pow]
    calc
      _ ≤ L^2 * (2 * ((Δ k ω)^4 + (D k)^2)) :=
        mul_le_mul hw' he (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hi (k : ℕ) (hk : k < N) :
      Integrable (fun ω => (Δ k ω)^4 + (D k)^2) μ :=
    ((hfour k hk).1).add (integrable_const _)
  have hR2 (k : ℕ) (hk : k < N) : MemLp (R k) 2 μ := by
    have hm : AEStronglyMeasurable (R k) μ := ((hRa k).mono (ℱ.le _)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).2
    apply ((hi k hk).const_mul 2).mono' (hm.pow 2)
    exact (he k hk).mono (fun ω hω => by simpa only [Real.norm_eq_abs, Pi.pow_apply, abs_of_nonneg (sq_nonneg (R k ω))] using hω)
  have hG2 (k : ℕ) (hk : k < N) : MemLp (G k) 2 μ := by
    have hm : AEStronglyMeasurable (G k) μ := ((hGa k hk).mono (ℱ.le _)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).2
    apply ((hi k hk).const_mul (2 * L^2)).mono' (hm.pow 2)
    exact (he' k hk).mono (fun ω hω => by simpa only [Real.norm_eq_abs, Pi.pow_apply, abs_of_nonneg (sq_nonneg (G k ω))] using hω)
  have hz (k : ℕ) (hk : k < N) : condExp (ℱ (τ k)) μ (G k) =ᵐ[μ] 0 := by
    have hRz := martingale_quadratic_increment_condExp_zero μ ℱ M A hM hQ hM2
      (τ k) (τ (k+1)) (hτ (Nat.le_succ k))
    have hg := condExp_mul_of_stronglyMeasurable_left (hW k hk)
      ((hG2 k hk).integrable (by norm_num)) ((hR2 k hk).integrable (by norm_num))
    filter_upwards [hg, hRz] with ω hω h₀
    change condExp (ℱ (τ k)) μ (G k) ω = W k ω * condExp (ℱ (τ k)) μ (R k) ω at hω
    change condExp (ℱ (τ k)) μ (R k) ω = 0 at h₀
    rw [hω, h₀, mul_zero, Pi.zero_apply]
  have ho := conditional_zero_partition_orthogonal μ ℱ τ hτ G N hG2 hGa hz
  change (∫ ω, (∑ k ∈ Finset.range N, G k ω)^2 ∂μ) ≤ _
  rw [integral_sq_sum_of_orthogonal μ G N hG2 ho, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  calc
    _ ≤ ∫ ω, 2 * L^2 * ((Δ k ω)^4 + (D k)^2) ∂μ :=
      integral_mono_ae (hG2 k hk').integrable_sq ((hi k hk').const_mul _) (he' k hk')
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (hfour k hk').1 (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (hfour k hk').2 _) (by positivity)

/-- Predictably weighted quadratic sums and the corresponding compensator
sums have the same mean-square limit along partitions with vanishing sum of
squared cell lengths. -/
theorem weighted_quadratic_partition_tendsto {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2 - A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ)
    (τ : ℕ → ℕ → ι) (hτ : ∀ n, Monotone (τ n)) (N : ℕ → ℕ)
    (W : ℕ → ℕ → Ω → ℝ)
    (hW : ∀ n k, k < N n → StronglyMeasurable[ℱ (τ n k)] (W n k))
    (L : ℝ) (hb : ∀ n k, k < N n → ∀ᵐ ω ∂μ, |W n k ω| ≤ L)
    (C D : ℝ) (δ : ℕ → ℕ → ℝ)
    (hmesh : Tendsto (fun n => ∑ k ∈ Finset.range (N n), (δ n k)^2) atTop (𝓝 0))
    (hfour : ∀ n k, k < N n →
      Integrable (fun ω => (M (τ n (k+1)) ω - M (τ n k) ω)^4) μ ∧
        (∫ ω, (M (τ n (k+1)) ω - M (τ n k) ω)^4 ∂μ) ≤ C * (δ n k)^2)
    (hclock : ∀ n k, k < N n →
      ∀ᵐ ω ∂μ, |A (τ n (k+1)) ω - A (τ n k) ω| ≤ D * δ n k) :
    Tendsto (fun n => ∫ ω, (∑ k ∈ Finset.range (N n), W n k ω *
      ((M (τ n (k+1)) ω - M (τ n k) ω)^2 - (A (τ n (k+1)) ω - A (τ n k) ω)))^2 ∂μ)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (g := fun n => 2 * L^2 * (C + D^2) * ∑ k ∈ Finset.range (N n), (δ n k)^2) _
    (by simpa only [mul_zero] using hmesh.const_mul (2 * L^2 * (C + D^2)))
  intro n
  convert weighted_quadratic_partition_error μ ℱ M A hM hQ hM2 (τ n) (hτ n) (N n)
    (W n) (hW n) L (hb n) (fun k => C * (δ n k)^2) (fun k => D * δ n k)
    (hfour n) (hclock n) using 1
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

end LSV
