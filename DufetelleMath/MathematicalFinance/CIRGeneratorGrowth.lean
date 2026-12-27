/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalGeneratorTest

/-! Linear growth of the physical generator under uniform derivative bounds. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The constant works for every derivative bound K, with explicit linear dependence on K. -/
theorem exists_cirPhysicalSpatialGenerator_linear_bound (ν rate ξ M N : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : ℝ), 0 ≤ K → ∀ (A C : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
      |A z.1| ≤ M → |C z.1| ≤ N →
      |cirPricePartial v z| ≤ K → |cirPricePartial (cirPricePartial v) z| ≤ K →
      |cirFactorPartial (cirPricePartial v) z| ≤ K → |cirFactorPartial v z| ≤ K →
      |cirFactorPartial (cirFactorPartial v) z| ≤ K →
      ‖cirPhysicalSpatialGenerator ν rate ξ A C v z‖ ≤ B * (1 + |z.2|) * K := by
  refine ⟨|rate/ν| * (|M|/2) * 2 + |N| + |ξ^2/2| * ((|ν|+|rate|) + 1),
    by positivity, ?_⟩
  intro K hK A C v z hA hC hx hxx hxy hy hyy
  let R := 1 + |z.2|
  have hR : |z.2| ≤ R := le_add_of_nonneg_left zero_le_one
  have hR₁ : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have hM : |A z.1 / 2| ≤ |M| / 2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hA.trans (le_abs_self M)) (by norm_num)
  have hN := hC.trans (le_abs_self N)
  have hm : |rate*z.2/ν| ≤ |rate/ν| * R := by
    rw [mul_div_right_comm,abs_mul]
    exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  have hd : |ν-rate*z.2| ≤ (|ν|+|rate|) * R := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,add_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) hR₁)
      (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  have hp : |cirPricePartial (cirPricePartial v) z - cirPricePartial v z| ≤ K+K :=
    (abs_sub _ _).trans (add_le_add hxx hx)
  rw [Real.norm_eq_abs,cirPhysicalSpatialGenerator]
  calc
    _ ≤ |rate/ν| * R * (|M|/2) * (K+K) + |N| * R * K +
        |ξ^2/2| * ((|ν|+|rate|) * R * K + R * K) := by
      refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
      · simp only [abs_mul]
        gcongr
      · rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (abs_add_le ..).trans ?_
        rw [abs_mul,abs_mul]
        gcongr
    _ = _ := by unfold R; ring

/-- Bounded coefficients and bounded first and second derivatives give a
uniform generator bound with at most linear growth in the factor. -/
theorem exists_cirPhysicalSpatialGenerator_bound (ν rate ξ M N K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A C : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
      |A z.1| ≤ M → |C z.1| ≤ N →
      |cirPricePartial v z| ≤ K → |cirPricePartial (cirPricePartial v) z| ≤ K →
      |cirFactorPartial (cirPricePartial v) z| ≤ K → |cirFactorPartial v z| ≤ K →
      |cirFactorPartial (cirFactorPartial v) z| ≤ K →
      ‖cirPhysicalSpatialGenerator ν rate ξ A C v z‖ ≤ B * (1 + |z.2|) := by
  obtain ⟨B,hB,h⟩ := exists_cirPhysicalSpatialGenerator_linear_bound ν rate ξ M N
  refine ⟨B*K,mul_nonneg hB hK,fun A C v z ha hc hx hxx hxy hy hyy => ?_⟩
  rw [mul_right_comm B K]
  exact h K hK A C v z ha hc hx hxx hxy hy hyy

end DufetelleMath.MathematicalFinance
