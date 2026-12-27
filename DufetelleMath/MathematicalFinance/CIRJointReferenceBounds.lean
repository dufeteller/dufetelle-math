/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSourceCoefficients

/-! A common local bound on reference coefficients, independent of the band. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

theorem exists_cirJointReferenceBounds {τ : Measure ℝ} {n : ℕ} (a : ℝ)
    {q c : ℕ → ℝ → ℝ → ℝ} {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C) :
    ∃ M : ℝ, 2 ≤ M ∧ |a| ≤ M ∧ ∀ᵐ t ∂τ,
      Measurable (q 0 t) ∧ Measurable (c 0 t) ∧ Measurable (cirCovarianceSourceValueJet c q 0 t) ∧
      ∀ x, |a/2*(1+q 0 t x)| ≤ M ∧ |c 0 t x| ≤ M ∧
        |cirCovarianceSourceValueJet c q 0 t x| ≤ M := by
  let D := C + (2 : ℝ)^(n+1)*(C*Q)
  let A := |a/2| *(1+Q)
  let M := max (max 2 |a|) (max A (max C D))
  have hd := isCIRBoundedPriceJet_covarianceValue hc hq
  have ha := isCIRBoundedPriceJet_priceValue (a/2) hq
  have h₀ : max 2 |a| ≤ M := le_max_left _ _
  have h₁ : max A (max C D) ≤ M := le_max_right _ _
  have h₂ : max C D ≤ M := (le_max_right _ _).trans h₁
  refine ⟨M,(le_max_left _ _).trans h₀,(le_max_right _ _).trans h₀,?_⟩
  filter_upwards [ha.bound,hc.bound,hd.bound] with t ht ht' ht''
  have em : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
  exact ⟨(hq.measurable 0 (Nat.zero_le _)).comp em,(hc.measurable 0 (Nat.zero_le _)).comp em,
    (hd.measurable 0 (Nat.zero_le _)).comp em,fun x =>
    ⟨(ht 0 (Nat.zero_le _) x).trans ((le_max_left _ _).trans h₁),
      (ht' 0 (Nat.zero_le _) x).trans ((le_max_left _ _).trans h₂),
      (ht'' 0 (Nat.zero_le _) x).trans ((le_max_right _ _).trans h₂)⟩⟩

end DufetelleMath.MathematicalFinance
