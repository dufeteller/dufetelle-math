/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ActiveQuoteReconstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform price convergence does not control the strike curvature in Dupire's quotient. -/

open Filter
open scoped Topology

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- A frequency-`n+1` perturbation localized by a strike cutoff. -/
def dupireStrikePerturbation (χ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) (K : ℝ) : ℝ :=
  ε / ((n : ℝ)+1)^2 * (χ K * Real.cos (((n : ℝ)+1) * (K-K₀)))

/-- The explicit strike derivative of the localized price perturbation. -/
def dupireStrikePerturbationD (χ χ₁ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) (K : ℝ) : ℝ :=
  ε / ((n : ℝ)+1)^2 * (χ₁ K * Real.cos (((n : ℝ)+1) * (K-K₀)) -
    ((n : ℝ)+1) * (χ K * Real.sin (((n : ℝ)+1) * (K-K₀))))

/-- The accompanying second strike derivative. -/
def dupireStrikePerturbationDD (χ χ₁ χ₂ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) (K : ℝ) : ℝ :=
  ε / ((n : ℝ)+1)^2 * (χ₂ K * Real.cos (((n : ℝ)+1) * (K-K₀)) -
    2 * ((n : ℝ)+1) * (χ₁ K * Real.sin (((n : ℝ)+1) * (K-K₀))) -
    ((n : ℝ)+1)^2 * (χ K * Real.cos (((n : ℝ)+1) * (K-K₀))))

theorem hasDerivAt_dupireStrikePerturbation (χ χ₁ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) {K : ℝ}
    (hχ : HasDerivAt χ (χ₁ K) K) :
    HasDerivAt (dupireStrikePerturbation χ K₀ ε n) (dupireStrikePerturbationD χ χ₁ K₀ ε n K) K := by
  let m : ℝ := n+1
  have hz : HasDerivAt (fun x => m * (x-K₀)) m K := by
    simpa using ((hasDerivAt_id K).sub_const K₀).const_mul m
  convert (hχ.mul hz.cos).const_mul (ε/m^2) using 1
  · rfl
  · unfold dupireStrikePerturbationD
    dsimp only [m]
    ring

theorem hasDerivAt_dupireStrikePerturbationD (χ χ₁ χ₂ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) {K : ℝ}
    (hχ : HasDerivAt χ (χ₁ K) K) (hχ₁ : HasDerivAt χ₁ (χ₂ K) K) :
    HasDerivAt (dupireStrikePerturbationD χ χ₁ K₀ ε n)
      (dupireStrikePerturbationDD χ χ₁ χ₂ K₀ ε n K) K := by
  let m : ℝ := n+1
  have hz : HasDerivAt (fun x => m * (x-K₀)) m K := by
    simpa using ((hasDerivAt_id K).sub_const K₀).const_mul m
  convert ((hχ₁.mul hz.cos).sub ((hχ.mul hz.sin).const_mul m)).const_mul (ε/m^2) using 1
  · rfl
  · unfold dupireStrikePerturbationDD
    dsimp only [m]
    ring

theorem abs_dupireStrikePerturbation_le (χ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) (K : ℝ)
    {C : ℝ} (hχ : |χ K| ≤ C) :
    |dupireStrikePerturbation χ K₀ ε n K| ≤ |ε| * C / ((n : ℝ)+1)^2 := by
  let m : ℝ := n+1
  change |ε/m^2 * (χ K * Real.cos (m * (K-K₀)))| ≤ |ε| * C / m^2
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg m), abs_mul]
  have hc : |χ K| * |Real.cos (((n : ℝ)+1) * (K-K₀))| ≤ C :=
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hχ
  calc
    _ ≤ (|ε| / m^2) * C := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem abs_dupireStrikePerturbationD_le (χ χ₁ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) (K : ℝ)
    {C C₁ : ℝ} (hχ : |χ K| ≤ C) (hχ₁ : |χ₁ K| ≤ C₁) :
    |dupireStrikePerturbationD χ χ₁ K₀ ε n K| ≤ |ε| * (C₁ + C) := by
  let m : ℝ := n+1
  let θ := m * (K-K₀)
  have hm : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hm2 : m ≤ m^2 := by nlinarith
  have h0 : 0 ≤ C := (abs_nonneg _).trans hχ
  have h1 : 0 ≤ C₁ := (abs_nonneg _).trans hχ₁
  have hh₁ : |χ₁ K * Real.cos θ| ≤ C₁ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hχ₁
  have hh₂ : |m * (χ K * Real.sin θ)| ≤ m*C := by
    rw [abs_mul,abs_of_pos hp,abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hχ) hp.le
  change |ε/m^2 * (χ₁ K * Real.cos θ - m * (χ K * Real.sin θ))| ≤ _
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg m)]
  calc
    _ ≤ (|ε|/m^2) * (C₁ + m*C) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hh₁ hh₂)) (by positivity)
    _ ≤ (|ε|/m^2) * (m^2 * (C₁+C)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hm2 h0, mul_le_mul_of_nonneg_right (show 1 ≤ m^2 by nlinarith) h1]
    _ = _ := by field_simp

theorem abs_dupireStrikePerturbationDD_le (χ χ₁ χ₂ : ℝ → ℝ) (K₀ ε : ℝ) (n : ℕ) (K : ℝ)
    {C C₁ C₂ : ℝ} (hχ : |χ K| ≤ C) (hχ₁ : |χ₁ K| ≤ C₁) (hχ₂ : |χ₂ K| ≤ C₂) :
    |dupireStrikePerturbationDD χ χ₁ χ₂ K₀ ε n K| ≤ |ε| * (C₂ + 2*C₁ + C) := by
  let m : ℝ := n+1
  let θ := m * (K-K₀)
  have hm : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : 0 < m := zero_lt_one.trans_le hm
  have h0 : 0 ≤ C := (abs_nonneg _).trans hχ
  have h1 : 0 ≤ C₁ := (abs_nonneg _).trans hχ₁
  have h2 : 0 ≤ C₂ := (abs_nonneg _).trans hχ₂
  have hh₀ : |m^2 * (χ K * Real.cos θ)| ≤ m^2*C := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hχ) (sq_nonneg _)
  have hh₁ : |2*m * (χ₁ K * Real.sin θ)| ≤ 2*m*C₁ := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*m),abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hχ₁) (by positivity)
  have hh₂ : |χ₂ K * Real.cos θ| ≤ C₂ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hχ₂
  change |ε/m^2 * (χ₂ K * Real.cos θ - 2*m * (χ₁ K * Real.sin θ) - m^2 * (χ K * Real.cos θ))| ≤ _
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg m)]
  calc
    _ ≤ (|ε|/m^2) * (C₂ + 2*m*C₁ + m^2*C) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hh₂ hh₁)) hh₀)) (by positivity)
    _ ≤ (|ε|/m^2) * (m^2 * (C₂+2*C₁+C)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (show m ≤ m^2 by nlinarith) (show 0 ≤ 2*C₁ by positivity),
        mul_le_mul_of_nonneg_right (show 1 ≤ m^2 by nlinarith) h2]
    _ = _ := by field_simp

/-- The curvature shift is exactly `-ε` at a unit plateau of the cutoff. -/
theorem dupireStrikePerturbationDD_center (χ χ₁ χ₂ : ℝ → ℝ) {K₀ ε : ℝ} (n : ℕ)
    (hχ : χ K₀ = 1) (hχ₂ : χ₂ K₀ = 0) :
    dupireStrikePerturbationDD χ χ₁ χ₂ K₀ ε n K₀ = -ε := by
  have hm : (n : ℝ)+1 ≠ 0 := by positivity
  simp only [dupireStrikePerturbationDD, sub_self, mul_zero, Real.cos_zero, Real.sin_zero, hχ,hχ₂,
    zero_sub, mul_one]
  field_simp [hm]

/-- At an interior strike with positive time derivative and curvature, a
fixed small curvature shift changes the Dupire variance by a strictly
positive amount independent of the frequency. -/
theorem dupireVariance_perturbed_center_ne (χ χ₁ χ₂ : ℝ → ℝ) {K₀ ε Ut D : ℝ} (n : ℕ)
    (hK : 0 < K₀) (hUt : 0 < Ut) (hε : 0 < ε) (hD : ε < D)
    (hχ : χ K₀ = 1) (hχ₂ : χ₂ K₀ = 0) :
    dupireVarianceFromJets K₀ Ut D <
      dupireVarianceFromJets K₀ Ut (D + dupireStrikePerturbationDD χ χ₁ χ₂ K₀ ε n K₀) := by
  rw [dupireStrikePerturbationDD_center χ χ₁ χ₂ n hχ hχ₂]
  unfold dupireVarianceFromJets
  apply div_lt_div_of_pos_left (by positivity) (by linarith [mul_pos (sq_pos_of_pos hK) (sub_pos.mpr hD)])
  exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hK)

/-- A cutoff of bounded amplitude gives a uniform error tending to zero. -/
theorem tendsto_dupireStrikePerturbation_uniformBound (ε C : ℝ) :
    Tendsto (fun n : ℕ => |ε| * C / ((n : ℝ)+1)^2) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h' := (h.pow 2).const_mul (|ε| * C)
  simpa only [one_div, inv_pow, div_eq_mul_inv, zero_pow (by norm_num : (2 : ℕ) ≠ 0), one_mul, mul_zero] using h'

/-- A localized sequence of uniformly vanishing price perturbations
preserves strict strike monotonicity and convexity when the original
margins dominate the derivative budgets. At the plateau strike its
Dupire variance has the same positive gap for every frequency. -/
theorem exists_dupire_uniform_price_obstruction
    (U Uₜ Uₖ Uₖₖ : ℝ → ℝ → ℝ) (χ χ₁ χ₂ : ℝ → ℝ)
    {t₀ K₀ ε C C₁ C₂ : ℝ} {D : Set (ℝ × ℝ)} (hcenter : (t₀,K₀) ∈ D)
    (hK₀ : 0 < K₀) (hε : 0 < ε) (hχ₀ : χ K₀ = 1) (hχ₂₀ : χ₂ K₀ = 0)
    (hderiv : ∀ t K, (t,K) ∈ D →
      HasDerivAt (fun r => U r K) (Uₜ t K) t ∧
      HasDerivAt (U t) (Uₖ t K) K ∧ HasDerivAt (Uₖ t) (Uₖₖ t K) K)
    (hcutoff : ∀ K, HasDerivAt χ (χ₁ K) K ∧ HasDerivAt χ₁ (χ₂ K) K)
    (hχ : ∀ K, |χ K| ≤ C) (hχ₁ : ∀ K, |χ₁ K| ≤ C₁) (hχ₂ : ∀ K, |χ₂ K| ≤ C₂)
    (hmargins : ∀ t K, (t,K) ∈ D → 0 < Uₜ t K ∧
      Uₖ t K < -ε*(C₁+C) ∧ ε*(C₂ + 2*C₁ + C) < Uₖₖ t K) :
    ∃ V Vₖ Vₖₖ : ℕ → ℝ → ℝ → ℝ, ∃ b : ℕ → ℝ, ∃ gap : ℝ,
      Tendsto b atTop (𝓝 0) ∧ 0 < gap ∧
      (∀ n t K, |V n t K - U t K| ≤ b n) ∧
      (∀ n t K, (t,K) ∈ D →
        HasDerivAt (fun r => V n r K) (Uₜ t K) t ∧
        HasDerivAt (V n t) (Vₖ n t K) K ∧ HasDerivAt (Vₖ n t) (Vₖₖ n t K) K ∧
        0 < Uₜ t K ∧ Vₖ n t K < 0 ∧ 0 < Vₖₖ n t K) ∧
      ∀ n, dupireVarianceFromJets K₀ (Uₜ t₀ K₀) (Vₖₖ n t₀ K₀) =
        dupireVarianceFromJets K₀ (Uₜ t₀ K₀) (Uₖₖ t₀ K₀) + gap := by
  let V n t K := U t K + dupireStrikePerturbation χ K₀ ε n K
  let Vₖ n t K := Uₖ t K + dupireStrikePerturbationD χ χ₁ K₀ ε n K
  let Vₖₖ n t K := Uₖₖ t K + dupireStrikePerturbationDD χ χ₁ χ₂ K₀ ε n K
  let D₀ := Uₖₖ t₀ K₀
  let g := dupireVarianceFromJets K₀ (Uₜ t₀ K₀) (D₀-ε) - dupireVarianceFromJets K₀ (Uₜ t₀ K₀) D₀
  have hC : 1 ≤ C := by simpa only [hχ₀, abs_one] using hχ K₀
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hχ₁ K₀)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hχ₂ K₀)
  have hUt := (hmargins t₀ K₀ hcenter).1
  have hD : ε < D₀ := by
    have h : ε ≤ ε*(C₂ + 2*C₁ + C) := by nlinarith
    exact h.trans_lt (hmargins t₀ K₀ hcenter).2.2
  have hg : 0 < g := by
    unfold g
    rw [sub_pos]
    have h := dupireVariance_perturbed_center_ne χ χ₁ χ₂ 0 hK₀ hUt hε hD hχ₀ hχ₂₀
    rw [dupireStrikePerturbationDD_center χ χ₁ χ₂ 0 hχ₀ hχ₂₀] at h
    simpa only [sub_eq_add_neg] using h
  refine ⟨V,Vₖ,Vₖₖ,_,g,tendsto_dupireStrikePerturbation_uniformBound ε C,hg,?_,?_,?_⟩
  · intro n t K
    simp only [V, add_sub_cancel_left]
    exact abs_dupireStrikePerturbation_le χ K₀ ε n K (hχ K)
  · intro n t K htK
    obtain ⟨ht,hK,hKK⟩ := hderiv t K htK
    obtain ⟨hmt,hmK,hmKK⟩ := hmargins t K htK
    refine ⟨ht.add_const _, hK.add (hasDerivAt_dupireStrikePerturbation χ χ₁ K₀ ε n (hcutoff K).1),
      hKK.add (hasDerivAt_dupireStrikePerturbationD χ χ₁ χ₂ K₀ ε n (hcutoff K).1 (hcutoff K).2),
      hmt, ?_, ?_⟩
    · have hb := abs_dupireStrikePerturbationD_le χ χ₁ K₀ ε n K (hχ K) (hχ₁ K)
      rw [abs_of_pos hε] at hb
      have hle := (le_abs_self _).trans hb
      dsimp only [Vₖ]
      linarith
    · have hb := abs_dupireStrikePerturbationDD_le χ χ₁ χ₂ K₀ ε n K (hχ K) (hχ₁ K) (hχ₂ K)
      rw [abs_of_pos hε] at hb
      have hle := (neg_le_abs _).trans hb
      dsimp only [Vₖₖ]
      linarith
  · intro n
    dsimp only [Vₖₖ,g,D₀]
    rw [dupireStrikePerturbationDD_center χ χ₁ χ₂ n hχ₀ hχ₂₀, ← sub_eq_add_neg]
    ring

end
end DufetelleMath.MathematicalFinance
