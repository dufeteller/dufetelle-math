/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Differentiation of a factor-state insertion in a two-cell affine
transform. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Inserting the factor Laplace parameter between affine transfer
matrices differentiates the quotient through the determinant of the
left transfer matrix. -/
theorem hasDerivAt_affine_factor_insertion_ratio
    (a b c d e f : ℂ) (hDet : a*d-b*c = 1) (hDen : c*f+d*e ≠ 0) :
    HasDerivAt (fun η : ℂ => (a*(f+η*e)+b*e)/(c*(f+η*e)+d*e))
      (e^2/(c*f+d*e)^2) 0 := by
  let N := fun η : ℂ => a*(f+η*e)+b*e
  let D := fun η : ℂ => c*(f+η*e)+d*e
  have he : HasDerivAt (fun η : ℂ => f+η*e) e 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℂ)).mul_const e).const_add f
  have hN : HasDerivAt N (a*e) 0 := (he.const_mul a).add_const (b*e)
  have hD : HasDerivAt D (c*e) 0 := (he.const_mul c).add_const (d*e)
  have hD₀ : D 0 = c*f+d*e := by simp [D]
  have hN₀ : N 0 = a*f+b*e := by simp [N]
  convert hN.div hD (by rwa [hD₀]) using 1
  rw [hD₀,hN₀]
  congr 1
  linear_combination (-e^2)*hDet

/-- The factor-marked characteristic function has the logarithmic
derivative displayed by the transfer matrix insertion. The scalar
prefactor is independent of the inserted terminal factor parameter. -/
theorem hasDerivAt_affine_factor_insertion
    (a b c d e f y C : ℂ) (ν : ℕ) (hDet : a*d-b*c = 1) (hDen : c*f+d*e ≠ 0) :
    HasDerivAt (fun η : ℂ =>
      C*Complex.exp (y*((a*(f+η*e)+b*e)/(c*(f+η*e)+d*e)))/(c*(f+η*e)+d*e)^ν)
      ((C*Complex.exp (y*((a*f+b*e)/(c*f+d*e)))/(c*f+d*e)^ν)*
        (y*(e/(c*f+d*e))^2-(ν:ℂ)*c*e/(c*f+d*e))) 0 := by
  let N := fun η : ℂ => a*(f+η*e)+b*e
  let D := fun η : ℂ => c*(f+η*e)+d*e
  let E := fun η : ℂ => C*Complex.exp (y*(N η/D η))
  have he : HasDerivAt (fun η : ℂ => f+η*e) e 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℂ)).mul_const e).const_add f
  have hD : HasDerivAt D (c*e) 0 := (he.const_mul c).add_const (d*e)
  have hD₀ : D 0 = c*f+d*e := by simp [D]
  have hN₀ : N 0 = a*f+b*e := by simp [N]
  have hQ : HasDerivAt (fun η => N η/D η) (e^2/(c*f+d*e)^2) 0 :=
    hasDerivAt_affine_factor_insertion_ratio a b c d e f hDet hDen
  have hExp : HasDerivAt E (E 0*(y*(e^2/(c*f+d*e)^2))) 0 := by
    convert (hQ.const_mul y).cexp.const_mul C using 1
    rw [mul_assoc]
  have hDpow : (fun x => D x^ν) 0 ≠ 0 := by change D 0^ν ≠ 0; rw [hD₀]; exact pow_ne_zero _ hDen
  have hh : HasDerivAt (fun η => E η/(D η)^ν)
      ((E 0*(y*(e^2/(c*f+d*e)^2))*(D 0)^ν-E 0*((ν:ℂ)*(D 0)^(ν-1)*(c*e)))/
        ((D 0)^ν)^2) 0 := hExp.div (hD.pow ν) hDpow
  have hE₀ : E 0 = C*Complex.exp (y*((a*f+b*e)/(c*f+d*e))) := by
    dsimp only [E]
    rw [hN₀,hD₀]
  convert hh using 1
  rw [hD₀,← hE₀]
  cases ν with
  | zero =>
    simp only [Nat.cast_zero,pow_zero,zero_mul,zero_div,sub_zero,div_one,mul_one,one_pow]
    rw [div_pow]
    simp
  | succ ν =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    field_simp [hDen]

end DufetelleMath.MathematicalFinance
