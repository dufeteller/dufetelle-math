/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmallIncrement
import DufetelleMath.MathematicalFinance.CIRPhysicalBranchRadius
import DufetelleMath.MathematicalFinance.CIRScalarSlice

/-! Simultaneous physical radius and scalar jet bounds for positive relative increments. -/

open Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async true
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

/-- The state radius can meet both a prescribed upper bound and the uniform
smallness condition on the quotient and root increments. -/
theorem exists_cirPhysicalBranchRadius_smallIncrement {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (n : ℕ) (a₀ Q C : ℝ) {H R ε : ℝ} (hH : 0 ≤ H) (hR : 0 < R) (hε : 0 < ε) :
    ∃ r d δ, IsCIRPhysicalBranchRadius hν hr n a₀ Q C H r d δ ∧ r ≤ R ∧
      r ≤ cirIncrementRadius (cirRescaledMomentBudget ν n) ε := by
  obtain ⟨r,d,δ,hradius,h⟩ := exists_cirPhysicalBranchRadius hν hr n a₀ Q C hH
    (lt_min hR (cirIncrementRadius_pos (cirRescaledMomentBudget ν n) hε))
  exact ⟨r,d,δ,hradius,le_min_iff.mp h⟩

/-- Tolerance in the physical scalar norm sufficient for a pointwise
tolerance on both the value and the first price derivative. -/
noncomputable def cirIncrementJetTolerance (ε : ℝ) :=
  ε / (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

theorem cirIncrementJetTolerance_pos {ε : ℝ} (hε : 0 < ε) : 0 < cirIncrementJetTolerance ε := by
  unfold cirIncrementJetTolerance
  positivity

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Z" => cirScalarBochnerJetDomain hT s
noncomputable local instance scalarIncrementNorm : Norm Z := ⟨cirScalarTimeJetNorm (s := s) hT⟩
local notation "C" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)
local notation "F[" z "," t "]" => scalarPriceRepresentative hT hs z t

/-- A common bound on the unscaled product of scalar jets controls both
increments and their classical first price derivatives at all dates. -/
theorem scalarPriceRepresentative_pair_value_deriv_le (w p : Z) {ε : ℝ}
    (hwp : ‖(w,p)‖ ≤ ε) (t : Icc (0 : ℝ) T) (x : ℝ) :
    |F[w,t] x| ≤ C*ε ∧ |deriv (F[w,t]) x| ≤ C*ε ∧
    |F[p,t] x| ≤ C*ε ∧ |deriv (F[p,t]) x| ≤ C*ε := by
  have hc : 0 ≤ C := by positivity
  have hb : max (cirScalarTimeJetNorm (s := s) hT w) (cirScalarTimeJetNorm (s := s) hT p) ≤ ε := hwp
  obtain ⟨hw,hp⟩ := max_le_iff.mp hb
  obtain ⟨hw₀,hw₁⟩ := scalarPriceRepresentative_value_deriv_le hT hs w t x
  obtain ⟨hp₀,hp₁⟩ := scalarPriceRepresentative_value_deriv_le hT hs p t x
  exact ⟨hw₀.trans (mul_le_mul_of_nonneg_left hw hc),hw₁.trans (mul_le_mul_of_nonneg_left hw hc),
    hp₀.trans (mul_le_mul_of_nonneg_left hp hc),hp₁.trans (mul_le_mul_of_nonneg_left hp hc)⟩

/-- With the corresponding jet tolerance, all four pointwise bounds have
the requested common upper bound. -/
theorem scalarPriceRepresentative_pair_of_tolerance (w p : Z) {ε : ℝ}
    (hwp : ‖(w,p)‖ ≤ cirIncrementJetTolerance ε) (t : Icc (0 : ℝ) T) (x : ℝ) :
    |F[w,t] x| ≤ ε ∧ |deriv (F[w,t]) x| ≤ ε ∧
    |F[p,t] x| ≤ ε ∧ |deriv (F[p,t]) x| ≤ ε := by
  have h := scalarPriceRepresentative_pair_value_deriv_le hT hs w p hwp t x
  have e : C * cirIncrementJetTolerance ε = ε := mul_div_cancel₀ _ (by positivity)
  exact ⟨h.1.trans_eq e,h.2.1.trans_eq e,h.2.2.1.trans_eq e,h.2.2.2.trans_eq e⟩

end DufetelleMath.MathematicalFinance
