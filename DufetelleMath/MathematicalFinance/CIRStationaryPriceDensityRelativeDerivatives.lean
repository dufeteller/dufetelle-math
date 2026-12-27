/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceDensity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Relative price derivative estimates of the normalized stationary reference. -/

open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The selected stationary density is smooth on the whole log-price line. -/
theorem contDiff_cirStationaryPriceDensity (b : ℝ) : ContDiff ℝ ⊤ (cirStationaryPriceDensity b) := by
  have hR : ContDiff ℝ ⊤ (fun x : ℝ => Real.sqrt (1+x^2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun _ => by positivity)
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hR))

/-- The first derivative factors into the density and its logarithmic score. -/
theorem deriv_cirStationaryPriceDensity_eq {b : ℝ} (hb : 1 ≤ b) :
    deriv (cirStationaryPriceDensity b) = fun x => b*cirPriceBandScore 0 x*cirStationaryPriceDensity b x := by
  funext x
  exact (div_eq_iff ((cirStationaryPriceDensity_positive_and_mass hb).1 x).ne').mp
    (deriv_cirStationaryPriceDensity_div hb x)

/-- At each finite order, all the price derivatives of the normalized
reference are bounded relative to the reference density itself. -/
theorem exists_cirStationaryPriceDensity_relativeDerivBound {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ x, ‖iteratedDeriv k (cirStationaryPriceDensity b) x‖ ≤
      C*cirStationaryPriceDensity b x := by
  let q := cirStationaryPriceDensity b
  let S (x : ℝ) := b*cirPriceBandScore 0 x
  have hq (x : ℝ) : 0 < q x := (cirStationaryPriceDensity_positive_and_mass hb).1 x
  have hQs : ContDiff ℝ ⊤ q := contDiff_cirStationaryPriceDensity b
  have hSs : ContDiff ℝ ⊤ S := contDiff_const.mul (contDiff_cirPriceBandScore 0)
  have he : deriv q = fun x => S x*q x := deriv_cirStationaryPriceDensity_eq hb
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,fun k hk x => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero,Real.norm_of_nonneg (hq x).le,one_mul]
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le n
    let B := b*D
    let E := (2 : ℝ)^n*B*C
    have hb₀ : 0 ≤ b := zero_le_one.trans hb
    have hB : 0 ≤ B := mul_nonneg hb₀ hD
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hSd (k : ℕ) (hk : k ≤ n) (x : ℝ) : ‖iteratedDeriv k S x‖ ≤ B := by
      change ‖iteratedDeriv k (fun x => b*cirPriceBandScore 0 x) x‖ ≤ B
      rw [iteratedDeriv_const_mul_field,norm_mul,Real.norm_of_nonneg hb₀]
      exact mul_le_mul_of_nonneg_left (hd k hk 0 x) hb₀
    refine ⟨max C E,hC.trans (le_max_left _ _),fun k hk x => ?_⟩
    by_cases hkn : k ≤ n
    · exact (hc k hkn x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hq x).le)
    · have hk' : k = n+1 := by omega
      subst k
      have hN : ContDiff ℝ n S := hSs.of_le le_top
      have hQ : ContDiff ℝ n q := hQs.of_le le_top
      have hNS : ‖iteratedDeriv (n+1) q x‖ ≤ E*q x := by
        rw [iteratedDeriv_succ',he,iteratedDeriv_fun_mul hN.contDiffAt hQ.contDiffAt]
        calc
          _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*B*(C*q x) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
            have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (n.choose j : ℝ))]
            gcongr
            · exact hSd j hj' x
            · exact hc (n-j) (Nat.sub_le _ _) x
          _ = E*q x := by
            simp_rw [← Finset.sum_mul]
            rw [show (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)) = (2 : ℝ)^n by exact_mod_cast Nat.sum_range_choose n]
            dsimp only [E]
            ring
      exact hNS.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hq x).le)

end DufetelleMath.MathematicalFinance
