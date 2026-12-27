/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevDerivativeBounds
import Foundations.Analysis.ChebyshevLobattoAliasing
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute mixed-derivative tail of Chebyshev–Lobatto tensor aliasing. -/

open Polynomial Polynomial.Chebyshev Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The order-`r` Chebyshev mode evaluated at the real coordinate `x`. -/
noncomputable def chebyshevDerivativeMode (r k : ℕ) (x : ℝ) : ℝ :=
  (derivative^[r] (T ℝ (k : ℤ))).eval x

/-- Reducing the mode indices preserves the mixed derivative majorant. -/
theorem norm_chebyshevDerivativeMode_mul_smul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : ℕ × ℕ → E) {q M : ℝ} (hcoeff : ∀ k : ℕ × ℕ, ‖coeff k‖ ≤ 4*M*q^(k.1+k.2))
    (i j : ℕ) (k : ℕ × ℕ) {u v : ℕ} (hu : u ≤ k.1) (hv : v ≤ k.2)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖(chebyshevDerivativeMode i u x*chebyshevDerivativeMode j v y) • coeff k‖ ≤
      4*M*((k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*q^(k.1+k.2)) := by
  have huR : (u : ℝ) ≤ k.1 := by exact_mod_cast hu
  have hvR : (v : ℝ) ≤ k.2 := by exact_mod_cast hv
  have h₁ := (abs_chebyshev_iterate_derivative_le u i hx).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg u) huR (2*i))
  have h₂ := (abs_chebyshev_iterate_derivative_le v j hy).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg v) hvR (2*j))
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ ((k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j))*(4*M*q^(k.1+k.2)) := by
      change |(derivative^[i] (T ℝ (u : ℤ))).eval x| *
        |(derivative^[j] (T ℝ (v : ℤ))).eval y| * ‖coeff k‖ ≤ _
      gcongr
      exact hcoeff k
    _ = 4*M*((k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*q^(k.1+k.2)) := by ring

/-- A Chebyshev coefficient decay of `4 M q^(k+l)` bounds the mixed
aliasing tail by the missed rectangular modes with factor `8 M`. -/
theorem norm_chebyshevLobatto_tensor_derivative_alias_tail_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (coeff : ℕ × ℕ → E) {p : ℕ} (hp : 0 < p) (i j : ℕ)
    {q M : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hcoeff : ∀ k : ℕ × ℕ, ‖coeff k‖ ≤ 4*M*q^(k.1+k.2))
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖(∑' k : ℕ × ℕ, (chebyshevDerivativeMode i k.1 x*chebyshevDerivativeMode j k.2 y) • coeff k) -
      (∑' k : ℕ × ℕ, (chebyshevDerivativeMode i (chebyshevLobattoFold p k.1) x*
          chebyshevDerivativeMode j (chebyshevLobattoFold p k.2) y) • coeff k)‖ ≤
      8*M*(∑' k : ℕ × ℕ, if p < k.1 ∨ p < k.2 then
        (k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*q^(k.1+k.2) else 0) := by
  let exactMode (k : ℕ × ℕ) : E :=
    (chebyshevDerivativeMode i k.1 x*chebyshevDerivativeMode j k.2 y) • coeff k
  let foldMode (k : ℕ × ℕ) : E :=
    (chebyshevDerivativeMode i (chebyshevLobattoFold p k.1) x*
      chebyshevDerivativeMode j (chebyshevLobattoFold p k.2) y) • coeff k
  let majorant (k : ℕ × ℕ) : ℝ := (k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*q^(k.1+k.2)
  let tail (k : ℕ × ℕ) : ℝ := if p < k.1 ∨ p < k.2 then majorant k else 0
  have hM : 0 ≤ M := by
    have h := (norm_nonneg (coeff (0,0))).trans (hcoeff (0,0))
    norm_num at h
    linarith
  have hmaj₀ (k : ℕ × ℕ) : 0 ≤ majorant k := by dsimp only [majorant]; positivity
  have hmaj : Summable majorant := by
    have hQ : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq₀]
    have hprod := (summable_pow_mul_geometric_of_norm_lt_one (2*i) hQ).mul_of_nonneg
      (summable_pow_mul_geometric_of_norm_lt_one (2*j) hQ)
      (fun k => by positivity) (fun k => by positivity)
    convert hprod using 1
    funext k
    dsimp only [majorant]
    rw [pow_add]
    ring
  have htail : Summable tail := by
    refine Summable.of_nonneg_of_le (f := majorant) (g := tail) (fun k => ?_) (fun k => ?_) hmaj
    · by_cases hk : p < k.1 ∨ p < k.2 <;> simp [tail,hk,hmaj₀]
    · by_cases hk : p < k.1 ∨ p < k.2 <;> simp [tail,hk,hmaj₀]
  have hA (k : ℕ × ℕ) : ‖exactMode k‖ ≤ 4*M*majorant k :=
    norm_chebyshevDerivativeMode_mul_smul_le coeff hcoeff i j k le_rfl le_rfl hx hy
  have hB (k : ℕ × ℕ) : ‖foldMode k‖ ≤ 4*M*majorant k :=
    norm_chebyshevDerivativeMode_mul_smul_le coeff hcoeff i j k
      (chebyshevLobattoFold_le p k.1).2 (chebyshevLobattoFold_le p k.2).2 hx hy
  have hsA := Summable.of_norm_bounded (hmaj.mul_left (4*M)) hA
  have hsB := Summable.of_norm_bounded (hmaj.mul_left (4*M)) hB
  have hD (k : ℕ × ℕ) : ‖exactMode k-foldMode k‖ ≤ 8*M*tail k := by
    by_cases hk : p < k.1 ∨ p < k.2
    · calc
        _ ≤ ‖exactMode k‖+‖foldMode k‖ := norm_sub_le _ _
        _ ≤ 4*M*majorant k+4*M*majorant k := add_le_add (hA k) (hB k)
        _ = _ := by simp only [tail,ite_eq_left hk]; ring
    · have h₁ := chebyshevLobattoFold_of_le hp (show k.1 ≤ p by omega)
      have h₂ := chebyshevLobattoFold_of_le hp (show k.2 ≤ p by omega)
      simp only [exactMode,foldMode,h₁,h₂,sub_self,norm_zero,tail,ite_eq_right hk,mul_zero,le_refl]
  have hsD := Summable.of_nonneg_of_le (fun k => norm_nonneg (exactMode k-foldMode k)) hD
    (htail.mul_left (8*M))
  change ‖(∑' k, exactMode k) - ∑' k, foldMode k‖ ≤ 8*M*(∑' k, tail k)
  rw [← hsA.tsum_sub hsB]
  exact (norm_tsum_le_tsum_norm hsD).trans
    ((hsD.tsum_le_tsum hD (htail.mul_left (8*M))).trans_eq (htail.tsum_mul_left (8*M)))

end DufetelleMath.Analysis
