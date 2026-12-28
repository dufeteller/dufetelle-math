/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! Adjoint weights for cumulative premiums and successive increments. -/

open Finset

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Add all absolute premium increments up to the fixing. -/
noncomputable def cumulativePremiumShock {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if j ≤ i then d j else 0

/-- The risk per absolute premium increment is the suffix sum of the
risks per unit of cumulative premium. -/
noncomputable def cumulativePremiumRiskAdjoint {n : ℕ} (l : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, if j ≤ i then l i else 0

theorem cumulativePremiumRiskAdjoint_pairing {n : ℕ} (l d : Fin n → ℝ) :
    (∑ i, l i*cumulativePremiumShock d i) =
      ∑ j, cumulativePremiumRiskAdjoint l j*d j := by
  classical
  unfold cumulativePremiumRiskAdjoint cumulativePremiumShock
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases h : j ≤ i <;> simp [h]

/-- Passing from cumulative prices to increments in each Jacobian column
carries the cumulative adjoint equation exactly to the increment adjoint. -/
theorem incrementPremiumRisk_solves {n : ℕ} {ι : Type*}
    (J ΔJ : Fin n → ι → ℝ) (l : Fin n → ℝ) (g : ι → ℝ)
    (hJ : ∀ i j, J i j = cumulativePremiumShock (fun k => ΔJ k j) i)
    (hl : ∀ j, (∑ i, l i*J i j) = g j) :
    ∀ j, (∑ i, cumulativePremiumRiskAdjoint l i*ΔJ i j) = g j := by
  intro j
  rw [← cumulativePremiumRiskAdjoint_pairing l (fun k => ΔJ k j)]
  simp_rw [← hJ]
  exact hl j

/-- A relative market shock is converted into absolute cell increments by
multiplying by the reference cell premium. -/
theorem relativePremiumRisk_pairing {n : ℕ} (l r ΔP : Fin n → ℝ) :
    (∑ i, l i*cumulativePremiumShock (fun j => ΔP j*r j) i) =
      ∑ j, (cumulativePremiumRiskAdjoint l j*ΔP j)*r j := by
  rw [cumulativePremiumRiskAdjoint_pairing]
  simp only [mul_assoc]

end DufetelleMath.MathematicalFinance
