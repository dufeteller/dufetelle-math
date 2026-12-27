/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Explicit bounds for the polynomially weighted tail in Lobatto estimates. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The factor comparing two consecutive terms of the Chebyshev derivative tail. -/
noncomputable def chebyshevDerivativeTailRatio (p r : ℕ) (q : ℝ) : ℝ :=
  q*(((p : ℝ)+2)/((p : ℝ)+1))^(2*r)

/-- If the ratio at the first missed mode is less than one, the full
polynomially weighted tail is bounded by the associated geometric series. -/
theorem tsum_chebyshevDerivativeTail_le (p r : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hr : chebyshevDerivativeTailRatio p r q < 1) :
    (∑' k : ℕ, ((k+(p+1) : ℕ) : ℝ)^(2*r)*q^(k+(p+1))) ≤
      ((p : ℝ)+1)^(2*r)*q^(p+1)/(1-chebyshevDerivativeTailRatio p r q) := by
  let ρ := chebyshevDerivativeTailRatio p r q
  let t (k : ℕ) := ((k+(p+1) : ℕ) : ℝ)^(2*r)*q^(k+(p+1))
  have hρ : 0 ≤ ρ := by dsimp only [ρ,chebyshevDerivativeTailRatio]; positivity
  have hnonneg (k : ℕ) : 0 ≤ t k := by dsimp only [t]; positivity
  have hstep (k : ℕ) : t (k+1) ≤ ρ*t k := by
    let m := ((k+(p+1) : ℕ) : ℝ)
    let a := ((p : ℝ)+2)/((p : ℝ)+1)
    have hp : (0 : ℝ) < (p : ℝ)+1 := by positivity
    have hm : m+1 ≤ a*m := by
      dsimp only [a]
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      have hkm : (p : ℝ)+1 ≤ m := by
        dsimp only [m]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith only [hkm]
    have ht : t (k+1) = ((m+1)^(2*r)*q^(k+(p+1)))*q := by
      dsimp only [t,m]
      rw [show k+1+(p+1) = (k+(p+1))+1 by omega, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have hpow := pow_le_pow_left₀ (show 0 ≤ m+1 by positivity) hm (2*r)
    calc
      t (k+1) = ((m+1)^(2*r)*q^(k+(p+1)))*q := ht
      _ ≤ ((a*m)^(2*r)*q^(k+(p+1)))*q := by gcongr
      _ = ρ*t k := by dsimp only [ρ,chebyshevDerivativeTailRatio,t,a,m]; rw [mul_pow]; ring
  have hgeom (k : ℕ) : t k ≤ t 0*ρ^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        t (k+1) ≤ ρ*t k := hstep k
        _ ≤ ρ*(t 0*ρ^k) := mul_le_mul_of_nonneg_left ih hρ
        _ = t 0*ρ^(k+1) := by rw [pow_succ]; ring
  have hg := (summable_geometric_of_lt_one hρ hr).mul_left (t 0)
  have hs := Summable.of_nonneg_of_le hnonneg hgeom hg
  change (∑' k, t k) ≤ _
  refine (hs.tsum_le_tsum hgeom hg).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ hr, ← div_eq_mul_inv]
  simp [t,ρ]

end DufetelleMath.Analysis
