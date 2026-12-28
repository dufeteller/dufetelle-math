/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxJetOrbits
import DufetelleMath.MathematicalFinance.CIRPairedFluxCoordinates
import DufetelleMath.MathematicalFinance.CIRUniformFluxAssembly

/-! Assembly of normalized scalar pivot coordinates in the two-weight source space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i : ℝ) b
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i,b])) 2 τ)
local notation "X[" b "," n "]" => cirWeakFluxJet (T := T) hν hr b n
local notation "P[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "A[" b "," n "]" => cirFluxJetCoord (T := T) hν hr b n

local notation "N[" b "," n "]" => cirOneWeightFluxJetNorm (T := T) hν hr b n
local notation "R[" b "," n "]" => RealizesCIRFluxPair (T := T) hν hr b n

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)] in
/-- Two scalar components with uniform weak jets assemble in a single weight. -/
theorem exists_cirWeakFluxJet_of_pivots (heavy : Bool)
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]
    (n : ℕ) {f g : Y[heavy]} {B C : ℝ}
    (hf : IsCIRPivotJet ν rate heavy f n B) (hg : IsCIRPivotJet ν rate heavy g n C) :
    ∃ U : X[heavy,n], N[heavy,n] U ≤ B+C ∧ R[heavy,n] U f g := by
  let p (i : ℤ) (d : Fin (n+1)) := bochnerPair (f i d.val) (g i d.val)
  have hp (i : ℤ) (d : Fin (n+1)) : ‖p i d‖ ≤ B+C :=
    (norm_bochnerPair_two_le _ _).trans (add_le_add (hf.bound i d.val (Nat.le_of_lt_succ d.isLt))
      (hg.bound i d.val (Nat.le_of_lt_succ d.isLt)))
  have he (i j : ℤ) (d : Fin (n+1)) :=
    cirBochnerFluxData_changeCenter_bochnerPair hν hr heavy i j _ _ _ _
      (hf.centers i j d.val (Nat.le_of_lt_succ d.isLt)) (hg.centers i j d.val (Nat.le_of_lt_succ d.isLt))
  have hd (i : ℤ) (d : Fin n) :=
    cirBochnerFluxHasWeakPriceDerivative_bochnerPair i heavy _ _ _ _
      ((hf.tests i).mono fun _ ht => ht d.val d.isLt)
      ((hg.tests i).mono fun _ ht => ht d.val d.isLt)
  exact exists_cirUniformFluxPriceSpace_of_bound hν hr heavy n p hp he hd

/-- The order-n physical source for the inverse. The paired norm is bounded
by the larger of the two component sums. -/
theorem exists_cirPairedFluxJet_of_pivots (n : ℕ)
    {f₀ g₀ : Y[false]} {f₁ g₁ : Y[true]} {B₀ B₁ C₀ C₁ : ℝ}
    (hf : IsCIRTwoWeightPivotJet f₀ f₁ n B₀ B₁) (hg : IsCIRTwoWeightPivotJet g₀ g₁ n C₀ C₁) :
    ∃ U : P[n], cirPairedFluxJetNorm hν hr n U ≤ max (B₀+C₀) (B₁+C₁) ∧
      R[false,n+1] U.val.1 f₀ g₀ ∧ R[true,n] U.val.2 f₁ g₁ := by
  obtain ⟨x,hx,ex⟩ := exists_cirWeakFluxJet_of_pivots hν hr false (n+1) hf.light hg.light
  obtain ⟨y,hy,ey⟩ := exists_cirWeakFluxJet_of_pivots hν hr true n hf.heavyJet hg.heavyJet
  exact exists_cirPairedFluxJet_of_coordinates hν hr n hf hg x y hx hy ex ey

end DufetelleMath.MathematicalFinance
