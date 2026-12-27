/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Algebraic bounds on conditional entropy sources using first inverse moments. -/
set_option autoImplicit false
namespace LSV.HestonPreparation

theorem log_square_moment_envelope (z : ℝ) :
    z^2 ≤ 4*(Real.exp z+Real.exp (-z)) := by
  by_cases hz : 0 ≤ z
  · have h : z/2 ≤ Real.exp (z/2) := by linarith [Real.add_one_le_exp (z/2)]
    have hs : (z/2)^2 ≤ (Real.exp (z/2))^2 :=
      (sq_le_sq₀ (by linarith) (Real.exp_pos _).le).2 h
    have heq : (Real.exp (z/2))^2=Real.exp z := by
      rw [pow_two, ← Real.exp_add, show z/2+z/2=z by ring]
    rw [heq] at hs
    nlinarith [Real.exp_pos (-z)]
  · have h : -z/2 ≤ Real.exp (-z/2) := by linarith [Real.add_one_le_exp (-z/2)]
    have hs : (-z/2)^2 ≤ (Real.exp (-z/2))^2 :=
      (sq_le_sq₀ (by linarith) (Real.exp_pos _).le).2 h
    have heq : (Real.exp (-z/2))^2=Real.exp (-z) := by
      rw [pow_two, ← Real.exp_add, show -z/2 + -z/2=-z by ring]
    rw [heq] at hs
    nlinarith [Real.exp_pos z]

theorem source_drift_factor_bound (θ y ε : ℝ) (hy : 0 < y) (he : 0 ≤ ε) :
    (θ-y)^2*(y+ε)/y^2 ≤ 2*(θ^2/y+y+θ^2*ε/y^2+ε) := by
  have h : (θ-y)^2 ≤ 2*(θ^2+y^2) := by nlinarith [sq_nonneg (θ+y)]
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ y+ε by linarith)
  calc
    _ ≤ (2*(θ^2+y^2))*(y+ε)/y^2 := div_le_div_of_nonneg_right h' (sq_nonneg y)
    _ = _ := by
      field_simp [hy.ne'] <;> ring

theorem source_correction_square_bound (ξ y ε q : ℝ) (hy : 0 < y)
    (he : 0 ≤ ε) (hq : 0 < q) (hq2 : q^2=y+ε) :
    (ξ*ε/(2*q^3))^2 ≤ ξ^2/(4*y) := by
  have hε : ε ≤ y+ε := by linarith
  have hε2 : ε^2 ≤ (y+ε)^2 := (sq_le_sq₀ he (by linarith)).2 hε
  have h1 := mul_le_mul_of_nonneg_right hε2 hy.le
  have h2 := mul_le_mul_of_nonneg_left (show y ≤ y+ε by linarith) (sq_nonneg (y+ε))
  have h3 : ε^2*y ≤ (y+ε)^3 := by nlinarith only [h1,h2]
  have h4 : ε^2*y ≤ q^6 := by
    rw [show q^6=(q^2)^3 by ring,hq2]
    exact h3
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ξ)
  apply (le_div_iff₀ (show 0 < 4*y by positivity)).2
  rw [div_pow, div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < (2*q^3)^2 by positivity)).2
  nlinarith only [h5]

theorem source_principal_square_bound (κ θ ξ y ε q : ℝ) (hξ : 0 < ξ)
    (hy : 0 < y) (he : 0 ≤ ε) (hq2 : q^2=y+ε) :
    (κ*(θ-y)*q/(ξ*y))^2 ≤
      2*(κ^2/ξ^2)*(θ^2/y+y+θ^2*ε/y^2+ε) := by
  have heq : (κ*(θ-y)*q/(ξ*y))^2 =
      (κ^2/ξ^2)*((θ-y)^2*(y+ε)/y^2) := by
    calc
      _ = κ^2*(θ-y)^2*q^2/(ξ^2*y^2) := by
        field_simp [hξ.ne',hy.ne'] <;> ring
      _ = _ := by rw [hq2]; field_simp [hξ.ne',hy.ne'] <;> ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (source_drift_factor_bound θ y ε hy he)
    (show 0 ≤ κ^2/ξ^2 by positivity)
  calc
    _ ≤ (κ^2/ξ^2)*(2*(θ^2/y+y+θ^2*ε/y^2+ε)) := h
    _ = _ := by ring

theorem entropy_H_square_bound (κ θ ξ ρ y ε q : ℝ)
    (hξ : 0 < ξ) (hy : 0 < y) (he : 0 ≤ ε) (hq : 0 < q)
    (hq2 : q^2=y+ε) :
    (ρ*(ξ*ε/(2*q^3)))^2+(κ*(θ-y)*q/(ξ*y)-ξ*ε/(2*q^3))^2 ≤
      4*(κ^2/ξ^2)*(θ^2/y+y+θ^2*ε/y^2+ε)+(ρ^2+2)*(ξ^2/(4*y)) := by
  let u := κ*(θ-y)*q/(ξ*y)
  let v := ξ*ε/(2*q^3)
  have hu := source_principal_square_bound κ θ ξ y ε q hξ hy he hq2
  have hv := source_correction_square_bound ξ y ε q hy he hq hq2
  change u^2 ≤ _ at hu
  change v^2 ≤ _ at hv
  change (ρ*v)^2+(u-v)^2 ≤ _
  have hρ := mul_le_mul_of_nonneg_left hv (sq_nonneg ρ)
  nlinarith only [hu,hv,hρ,sq_nonneg (u+v)]

-- A standalone check of the boundary cutoff exponent.
theorem boundary_cutoff_exponent (p r : ℝ) (hp : 1 < p) (hr : 0 < r) :
    0 < (p-1)/r := div_pos (by linarith) hr

end LSV.HestonPreparation
