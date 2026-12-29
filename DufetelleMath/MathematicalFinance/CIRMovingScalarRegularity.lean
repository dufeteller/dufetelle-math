/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetData

/-! Peeling off the first price derivative preserves exactly the Lipschitz regularity at the highest order. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : ι → Θ → ℝ → ℝ}
local notation "Dx[" u "]" => fun (i : ι) (t : Θ) => deriv ((u) i t)

theorem HasCIRPriceDerivatives.of_le (hf : HasCIRPriceDerivatives n f)
    {k : ℕ} (hk : k ≤ n) : HasCIRPriceDerivatives k f := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun i => ⟨fun l hl => (h i).continuous l (hl.trans hk),
    fun l hl => (h i).bounded l (hl.trans hk),fun l hl => (h i).differentiable l (hl.trans_le hk),
    fun l hl => (h i).lipschitz l (hl.trans hk)⟩⟩

theorem HasCIRPriceDerivatives.priceDeriv (hf : HasCIRPriceDerivatives (n+1) f) :
    HasCIRPriceDerivatives n (Dx[f]) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun i => ⟨?_,?_,?_,?_⟩⟩
  · intro l hl
    simpa only [iteratedDeriv_succ'] using (h i).continuous (l+1) (Nat.succ_le_succ hl)
  · intro l hl
    simpa only [iteratedDeriv_succ'] using (h i).bounded (l+1) (Nat.succ_le_succ hl)
  · intro l hl
    simpa only [iteratedDeriv_succ'] using (h i).differentiable (l+1) (Nat.succ_lt_succ hl)
  · intro l hl
    simpa only [iteratedDeriv_succ'] using (h i).lipschitz (l+1) (Nat.succ_le_succ hl)

theorem HasCIRPriceDerivatives.differentiable (hf : HasCIRPriceDerivatives (n+1) f) (i : ι) (t : Θ) :
    Differentiable ℝ (f i t) := by
  obtain ⟨_,_,h⟩ := hf
  simpa only [iteratedDeriv_zero] using (h i).differentiable 0 (Nat.zero_lt_succ n) t

theorem HasCIRPriceDerivatives.succ (hf : HasCIRPriceDerivatives 0 f)
    (hg : HasCIRPriceDerivatives n g)
    (hd : ∀ i t x, HasDerivAt (f i t) (g i t x) x) :
    HasCIRPriceDerivatives (n+1) f := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,_,e⟩ := hg
  have he (i : ι) (t : Θ) : deriv (f i t) = g i t := funext fun x => (hd i t x).deriv
  refine ⟨max C D,hC.trans (le_max_left _ _),fun i => ⟨?_,?_,?_,?_⟩⟩
  · rintro (_|l) hl
    · exact (h i).continuous 0 le_rfl
    · simpa only [iteratedDeriv_succ',he] using (e i).continuous l (Nat.le_of_succ_le_succ hl)
  · rintro (_|l) hl t x
    · exact ((h i).bounded 0 le_rfl t x).trans (le_max_left _ _)
    · rw [iteratedDeriv_succ',he]
      exact ((e i).bounded l (Nat.le_of_succ_le_succ hl) t x).trans (le_max_right _ _)
  · rintro (_|l) hl t
    · rw [iteratedDeriv_zero]
      exact fun x => (hd i t x).differentiableAt
    · rw [iteratedDeriv_succ',he]
      exact (e i).differentiable l (Nat.lt_of_succ_lt_succ hl) t
  · rintro (_|l) hl t x y
    · exact ((h i).lipschitz 0 le_rfl t x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · rw [iteratedDeriv_succ',he]
      exact ((e i).lipschitz l (Nat.le_of_succ_le_succ hl) t x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end DufetelleMath.MathematicalFinance
