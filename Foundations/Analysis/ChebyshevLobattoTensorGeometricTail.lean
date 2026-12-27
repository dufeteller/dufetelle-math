/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevWeightedGeometricTail
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Computable rectangular Chebyshev derivative tails by geometric comparison. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The nonnegative majorant for one Chebyshev derivative mode. -/
noncomputable def chebyshevDerivativeMajorant (r : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ)^(2*r)*q^k

private theorem summable_chebyshevDerivativeMajorant (r : ℕ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) : Summable (chebyshevDerivativeMajorant r q) :=
  summable_pow_mul_geometric_of_norm_lt_one _ (by simpa only [Real.norm_eq_abs,abs_of_nonneg hq₀] using hq₁)

/-- The high-mode tail written with a cutoff is bounded by the first missed
term divided by one minus its upper geometric ratio. -/
theorem tsum_chebyshevDerivativeMajorant_cutoff_le (p r : ℕ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hr : chebyshevDerivativeTailRatio p r q < 1) :
    (∑' k : ℕ, if p < k then chebyshevDerivativeMajorant r q k else 0) ≤
      chebyshevDerivativeMajorant r q (p+1)/(1-chebyshevDerivativeTailRatio p r q) := by
  let w := chebyshevDerivativeMajorant r q
  let f (k : ℕ) := if p < k then w k else 0
  have hw (k : ℕ) : 0 ≤ w k := by dsimp only [w,chebyshevDerivativeMajorant]; positivity
  have hf : Summable f :=
    Summable.of_nonneg_of_le (f := w) (g := f) (fun k => by by_cases hk : p < k <;> simp [f,hk,hw])
      (fun k => by by_cases hk : p < k <;> simp [f,hk,hw]) (summable_chebyshevDerivativeMajorant r hq₀ hq₁)
  have hz : ∑ k ∈ Finset.range (p+1), f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    exact ite_eq_right (show ¬ p < k by omega)
  have ht (k : ℕ) : f (k+(p+1)) = w (k+(p+1)) := ite_eq_left (show p < k+(p+1) by omega)
  change (∑' k, f k) ≤ _
  rw [← hf.sum_add_tsum_nat_add (p+1),hz,zero_add]
  simp_rw [ht]
  simpa only [w,chebyshevDerivativeMajorant,Nat.cast_add,Nat.cast_one] using
    tsum_chebyshevDerivativeTail_le p r hq₀ hr

/-- A rectangular tail is bounded by the two individual geometric tails
multiplied by the full majorants in the respective other coordinate. -/
theorem tsum_chebyshevLobatto_tensor_majorant_le (p i j : ℕ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hi : chebyshevDerivativeTailRatio p i q < 1) (hj : chebyshevDerivativeTailRatio p j q < 1) :
    let T (r : ℕ) := chebyshevDerivativeMajorant r q (p+1)/(1-chebyshevDerivativeTailRatio p r q)
    let S (r : ℕ) := ∑' k, chebyshevDerivativeMajorant r q k
    (∑' k : ℕ × ℕ, if p < k.1 ∨ p < k.2 then
        (k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*q^(k.1+k.2) else 0) ≤ T i*S j+S i*T j := by
  intro T S
  let w (r : ℕ) := chebyshevDerivativeMajorant r q
  let f (r k : ℕ) := if p < k then w r k else 0
  have hw₀ (r k : ℕ) : 0 ≤ w r k := by dsimp only [w,chebyshevDerivativeMajorant]; positivity
  have hf₀ (r k : ℕ) : 0 ≤ f r k := by by_cases hk : p < k <;> simp [f,hk,hw₀]
  have hw (r : ℕ) : Summable (w r) := summable_chebyshevDerivativeMajorant r hq₀ hq₁
  have hf (r : ℕ) : Summable (f r) := Summable.of_nonneg_of_le (f := w r) (g := f r) (hf₀ r)
    (fun k => by by_cases hk : p < k <;> simp [f,hk,hw₀]) (hw r)
  let U (k : ℕ × ℕ) := f i k.1*w j k.2
  let V (k : ℕ × ℕ) := w i k.1*f j k.2
  let P (k : ℕ × ℕ) := if p < k.1 ∨ p < k.2 then w i k.1*w j k.2 else 0
  have hU : Summable U := (hf i).mul_of_nonneg (hw j) (hf₀ i) (hw₀ j)
  have hV : Summable V := (hw i).mul_of_nonneg (hf j) (hw₀ i) (hf₀ j)
  have hP₀ (k : ℕ × ℕ) : 0 ≤ P k := by
    by_cases hk : p < k.1 ∨ p < k.2 <;> simp [P,hk,mul_nonneg (hw₀ i k.1) (hw₀ j k.2)]
  have hDom (k : ℕ × ℕ) : P k ≤ U k+V k := by
    have hNonneg := mul_nonneg (hw₀ i k.1) (hw₀ j k.2)
    by_cases h₁ : p < k.1 <;> by_cases h₂ : p < k.2 <;> simp [P,U,V,f,h₁,h₂,hNonneg]
  have hP := Summable.of_nonneg_of_le hP₀ hDom (hU.add hV)
  have hEq (k : ℕ × ℕ) : (if p < k.1 ∨ p < k.2 then
      (k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*q^(k.1+k.2) else 0) = P k := by
    simp only [P,w,chebyshevDerivativeMajorant,pow_add]
    congr 1
    ring
  simp_rw [hEq]
  calc
    _ ≤ (∑' k : ℕ × ℕ, (U k+V k)) := hP.tsum_le_tsum hDom (hU.add hV)
    _ = (∑' k, f i k)*S j+S i*(∑' k, f j k) := by
      rw [hU.tsum_add hV,← (hf i).tsum_mul_tsum (hw j) hU,← (hw i).tsum_mul_tsum (hf j) hV]
    _ ≤ T i*S j+S i*T j := add_le_add
      (mul_le_mul_of_nonneg_right (tsum_chebyshevDerivativeMajorant_cutoff_le p i hq₀ hq₁ hi)
        (tsum_nonneg (hw₀ j)))
      (mul_le_mul_of_nonneg_left (tsum_chebyshevDerivativeMajorant_cutoff_le p j hq₀ hq₁ hj)
        (tsum_nonneg (hw₀ i)))

end DufetelleMath.Analysis
