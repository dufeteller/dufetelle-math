/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceBandScoreDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Uniform bounds for all price derivatives of the localization score. -/

open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

private noncomputable def priceBandInverseRadius (x : ℝ) : ℝ := (Real.sqrt (1+x^2))⁻¹

private theorem contDiff_priceBandInverseRadius : ContDiff ℝ ⊤ priceBandInverseRadius := by
  have h : ContDiff ℝ ⊤ (fun x : ℝ => 1+x^2) := contDiff_const.add (contDiff_id.pow 2)
  exact (h.sqrt (fun _ => by positivity)).inv (fun _ => by positivity)

/-- The logarithmic localization score is smooth for every center. -/
theorem contDiff_cirPriceBandScore (j : ℝ) : ContDiff ℝ ⊤ (cirPriceBandScore j) := by
  have h : ContDiff ℝ ⊤ (fun x : ℝ => x-j) := contDiff_id.sub contDiff_const
  have hs : ContDiff ℝ ⊤ (fun x : ℝ => Real.sqrt (1+(x-j)^2)) :=
    (contDiff_const.add (h.pow 2)).sqrt (fun _ => by positivity)
  exact h.neg.div hs (fun _ => by positivity)

private theorem deriv_priceBandInverseRadius : deriv priceBandInverseRadius =
    fun x => cirPriceBandScore 0 x*priceBandInverseRadius x*priceBandInverseRadius x := by
  funext x
  have h₀ : HasDerivAt (fun x : ℝ => 1+x^2) (2*x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
  have hpos : 0 < 1+x^2 := by positivity
  have h := (h₀.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
  change HasDerivAt priceBandInverseRadius _ x at h
  rw [h.deriv]
  simp only [priceBandInverseRadius,cirPriceBandScore,sub_zero]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

private theorem deriv_priceBandScore_zero : deriv (cirPriceBandScore 0) =
    fun x => -(priceBandInverseRadius x*priceBandInverseRadius x*priceBandInverseRadius x) := by
  funext x
  rw [(hasDerivAt_cirPriceBandScore 0 x).deriv,sub_zero]
  unfold priceBandInverseRadius
  rw [neg_div,one_div,mul_assoc,← pow_three,inv_pow]

private theorem norm_priceBandInverseRadius_le (x : ℝ) : ‖priceBandInverseRadius x‖ ≤ 1 := by
  have he : 1 ≤ Real.sqrt (1+x^2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+x^2 by linarith [sq_nonneg x])
  rw [priceBandInverseRadius,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ he

private theorem bounded_iteratedDeriv_mul {f g : ℝ → ℝ} (n : ℕ)
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hfb : ∀ i ≤ n, ∀ x, ‖iteratedDeriv i f x‖ ≤ F)
    (hgb : ∀ i ≤ n, ∀ x, ‖iteratedDeriv i g x‖ ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ x, ‖iteratedDeriv i (fun x => f x*g x) x‖ ≤ C := by
  let C := ∑ k ∈ Finset.range (n+1), (2 : ℝ)^k*F*G
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C,hC,?_⟩
  intro i hi x
  rw [iteratedDeriv_fun_mul (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ)*F*G := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (i.choose j : ℝ))]
      gcongr
      · exact hfb j (hj'.trans hi) x
      · exact hgb (i-j) ((Nat.sub_le _ _).trans hi) x
    _ = (2 : ℝ)^i*F*G := by
      simp_rw [← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose i
    _ ≤ C := Finset.single_le_sum (f := fun k => (2 : ℝ)^k*F*G) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem bounded_cirPriceBandDirections (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i ≤ n, ∀ x, ‖iteratedDeriv i (cirPriceBandScore 0) x‖ ≤ C ∧
      ‖iteratedDeriv i priceBandInverseRadius x‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro i hi x
    rw [Nat.eq_zero_of_le_zero hi,iteratedDeriv_zero,iteratedDeriv_zero]
    exact ⟨norm_cirPriceBandScore_le 0 x,norm_priceBandInverseRadius_le x⟩
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    let f := cirPriceBandScore 0
    let g := priceBandInverseRadius
    have hf : ContDiff ℝ ⊤ f := contDiff_cirPriceBandScore 0
    have hg : ContDiff ℝ ⊤ g := contDiff_priceBandInverseRadius
    have hfb (i : ℕ) (hi : i ≤ n) (x : ℝ) := (h i hi x).1
    have hgb (i : ℕ) (hi : i ≤ n) (x : ℝ) := (h i hi x).2
    obtain ⟨D,hD,hgg⟩ := bounded_iteratedDeriv_mul n hg hg hC hC hgb hgb
    obtain ⟨E,hE,hggg⟩ := bounded_iteratedDeriv_mul n (hg.mul hg) hg hD hC hgg hgb
    obtain ⟨F,hF,hfg⟩ := bounded_iteratedDeriv_mul n hf hg hC hC hfb hgb
    obtain ⟨G,_,hfgg⟩ := bounded_iteratedDeriv_mul n (hf.mul hg) hg hF hC hfg hgb
    refine ⟨max C (max E G),hC.trans (le_max_left _ _),?_⟩
    intro i hi x
    by_cases hle : i ≤ n
    · exact ⟨(h i hle x).1.trans (le_max_left _ _),(h i hle x).2.trans (le_max_left _ _)⟩
    · have he : i = n+1 := by omega
      rw [he,iteratedDeriv_succ',iteratedDeriv_succ',deriv_priceBandScore_zero,deriv_priceBandInverseRadius]
      rw [iteratedDeriv_fun_neg,norm_neg]
      exact ⟨(hggg n le_rfl x).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hfgg n le_rfl x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- For every finite order there is a bound for all lower price derivatives
of the localization score, uniform over the price center and point. -/
theorem exists_norm_iteratedDeriv_cirPriceBandScore_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i ≤ n, ∀ j x, ‖iteratedDeriv i (cirPriceBandScore j) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := bounded_cirPriceBandDirections n
  refine ⟨C,hC,?_⟩
  intro i hi j x
  have he : cirPriceBandScore j = fun t => cirPriceBandScore 0 (t+(-j)) := by
    funext t
    simp only [cirPriceBandScore,sub_eq_add_neg,neg_zero,add_zero]
  rw [he,iteratedDeriv_comp_add_const]
  exact (h i hi (x+(-j))).1

end DufetelleMath.MathematicalFinance
