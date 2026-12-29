/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarRegularity

/-! Zeroth price order consists of a uniformly bounded, uniformly Lipschitz family continuous in time at each price. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : ι → Θ → ℝ → ℝ}
local notation "Dx[" u "]" => fun (i : ι) (t : Θ) => deriv ((u) i t)

theorem hasCIRPriceDerivatives_zero_iff :
    HasCIRPriceDerivatives 0 f ↔ ∃ C : ℝ, 0 ≤ C ∧
      (∀ i x, Continuous (fun t => f i t x)) ∧ (∀ i t x, ‖f i t x‖ ≤ C) ∧
        ∀ i t x y, ‖f i t x - f i t y‖ ≤ C * |x-y| := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_,?_,?_⟩
    · exact fun i => by simpa only [iteratedDeriv_zero] using (h i).continuous 0 le_rfl
    · exact fun i => by simpa only [iteratedDeriv_zero] using (h i).bounded 0 le_rfl
    · exact fun i => by simpa only [iteratedDeriv_zero] using (h i).lipschitz 0 le_rfl
  · rintro ⟨C,hC,hc,hb,hl⟩
    refine ⟨C,hC,fun i => ⟨?_,?_,fun k hk => (Nat.not_lt_zero k hk).elim,?_⟩⟩
    · intro k hk
      simpa only [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero] using hc i
    · intro k hk
      simpa only [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero] using hb i
    · intro k hk
      simpa only [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero] using hl i

theorem hasCIRPriceDerivatives_const (n : ℕ) (c : ℝ) :
    HasCIRPriceDerivatives (ι := ι) (Θ := Θ) n (fun _ _ _ => c) := by
  refine ⟨‖c‖,norm_nonneg _,fun i => ⟨?_,?_,?_,?_⟩⟩
  · intro k _ x
    simp only [iteratedDeriv_const]
    exact continuous_const
  · intro k _ t x
    rw [iteratedDeriv_const]
    split <;> simp
  · intro k _ t
    rw [show iteratedDeriv k (fun _ : ℝ => c) = (fun _ => if k = 0 then c else 0)
      from funext fun _ => iteratedDeriv_const]
    exact differentiable_const _
  · intro k _ t x y
    rw [iteratedDeriv_const,iteratedDeriv_const,sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (abs_nonneg _)

theorem HasCIRPriceDerivatives.mul_zero (hf : HasCIRPriceDerivatives 0 f)
    (hg : HasCIRPriceDerivatives 0 g) :
    HasCIRPriceDerivatives 0 (fun i t x => f i t x * g i t x) := by
  obtain ⟨A,hA,hf',fb,fl⟩ := hasCIRPriceDerivatives_zero_iff.mp hf
  obtain ⟨B,hB,hg',gb,gl⟩ := hasCIRPriceDerivatives_zero_iff.mp hg
  refine hasCIRPriceDerivatives_zero_iff.mpr ⟨A*B+A*B,by positivity,
    fun i x => (hf' i x).mul (hg' i x),?_,?_⟩
  · intro i t x
    rw [norm_mul]
    exact (mul_le_mul (fb i t x) (gb i t x) (norm_nonneg _) hA).trans
      (le_add_of_nonneg_right (by positivity))
  · intro i t x y
    rw [show f i t x * g i t x - f i t y * g i t y =
      (f i t x - f i t y)*g i t x + f i t y*(g i t x - g i t y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (fl i t x y) (gb i t x) (norm_nonneg _) (by positivity))
      (mul_le_mul (fb i t y) (gl i t x y) (norm_nonneg _) hA)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
