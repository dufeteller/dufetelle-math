/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.CalendarVarianceJets
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.Complex.Basic

/-! The marked affine fibre transform and its factorial moment recurrence. -/

open DufetelleMath.Analysis
open scoped PowerSeries

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open PowerSeries

/-- The formal logarithmic increment of the affine transform in its
terminal variance loading. Its geometric term represents the change
in initial-variance amplitude. -/
noncomputable def affineFibreLogIncrement (ν y α β : ℂ) : PowerSeries ℂ :=
  C (-ν) * ((log ℂ).rescale (-β)) + C (y*α) * (X * mk (fun n => β^n))

theorem constantCoeff_affineFibreLogIncrement (ν y α β : ℂ) :
    constantCoeff (affineFibreLogIncrement ν y α β) = 0 := by
  have he : constantCoeff ((log ℂ).rescale (-β)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_rescale,coeff_log]
    simp
  simp only [affineFibreLogIncrement,map_add,map_mul,he,constantCoeff_X,mul_zero,zero_mul,zero_add]

/-- The factorial coefficient of the logarithm is the sum of the
immigration and initial-variance terms of the marked affine transform. -/
theorem factorialJet_affineFibreLogIncrement (ν y α β : ℂ) (n : ℕ) :
    factorialJet (affineFibreLogIncrement ν y α β) (n+1) =
      (n.factorial:ℂ)*ν*β^(n+1)+((n+1).factorial:ℂ)*y*α*β^n := by
  unfold factorialJet affineFibreLogIncrement
  have hSigns : (-β)^(n+1)*(-1:ℂ)^(n+1+1) = -β^(n+1) := by
    rw [pow_succ (-1:ℂ),← mul_assoc,← mul_pow,neg_mul_neg,mul_one,mul_neg,mul_one]
  rw [map_add,coeff_C_mul,coeff_C_mul,coeff_rescale,coeff_log,ite_eq_right (Nat.succ_ne_zero n),
    coeff_succ_X_mul,coeff_mk]
  simp only [map_div₀,map_pow,map_neg,map_add,map_one,map_natCast,Nat.cast_succ]
  have hN : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [show (-β)^(n+1)*((-1:ℂ)^(n+1+1)/((n:ℂ)+1)) =
      -β^(n+1)/((n:ℂ)+1) by rw [← mul_div_assoc,hSigns]]
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hN]

/-- The normalized formal affine transform has the prescribed base
Fourier mode at zero terminal loading. -/
noncomputable def affineFibreMomentSeries (base ν y α β : ℂ) : PowerSeries ℂ :=
  C base * (exp ℂ).subst (affineFibreLogIncrement ν y α β)

theorem factorialJet_affineFibreMomentSeries_zero (base ν y α β : ℂ) :
    factorialJet (affineFibreMomentSeries base ν y α β) 0 = base := by
  have hL := constantCoeff_affineFibreLogIncrement ν y α β
  rw [factorialJet_zero,affineFibreMomentSeries,map_mul,constantCoeff_C,
    constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero (by
      simpa only [← constantCoeff_eq] using hL)]
  simp

theorem factorialJet_derivative (f : PowerSeries ℂ) (n : ℕ) :
    factorialJet (d⁄dX f) n = factorialJet f (n+1) := by
  rw [factorialJet,factorialJet,coeff_derivative,Nat.factorial_succ]
  push_cast
  ring

/-- The marked moments satisfy the factorial derivative recurrence of
the affine logarithm, with no hypotheses on the complex coefficients. -/
theorem factorialJet_affineFibreMomentSeries_succ (base ν y α β : ℂ) (n : ℕ) :
    let M := affineFibreMomentSeries base ν y α β
    factorialJet M (n+1) =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ)*factorialJet M k*
        (((n-k).factorial:ℂ)*ν*β^(n-k+1)+
          ((n-k+1).factorial:ℂ)*y*α*β^(n-k)) := by
  intro M
  let L := affineFibreLogIncrement ν y α β
  have hSub : HasSubst L := HasSubst.of_constantCoeff_zero' (constantCoeff_affineFibreLogIncrement ν y α β)
  have hD : d⁄dX M = M * d⁄dX L := by
    change d⁄dX (C base * (exp ℂ).subst L) = (C base * (exp ℂ).subst L) * d⁄dX L
    rw [Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,
      derivative_subst (hg := hSub),derivative_exp,mul_assoc]
  rw [← factorialJet_derivative,hD,factorialJet_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [factorialJet_derivative,factorialJet_affineFibreLogIncrement]

end DufetelleMath.MathematicalFinance
