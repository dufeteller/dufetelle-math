/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxJetOrbits
import DufetelleMath.MathematicalFinance.CIRFluxPairConsistency
import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotProduct

/-! Pairing normalized components in the domain of the two-weight inverse. -/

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

private abbrev jetNormWith {X : Type} (G : NormedAddCommGroup X) (u : X) : ℝ :=
  letI : NormedAddCommGroup X := G
  ‖u‖

/-- Norm of either one-weight jet in the paired source. -/
noncomputable def cirOneWeightFluxJetNorm (heavy : Bool)
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]
    (n : ℕ) :=
  jetNormWith (cirUniformFluxPriceSpace (T := T) (lt_trans zero_lt_one hν) hr heavy n).normedAddCommGroup

/-- All components at the specified centers and derivative orders. -/
def RealizesCIRFluxPair (heavy : Bool)
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]
    (n : ℕ) (u : X[heavy,n]) (f g : Y[heavy]) : Prop :=
  ∀ (i : ℤ) (d : Fin (n+1)), A[heavy,n] u d i = bochnerPair (f i d.val) (g i d.val)

local notation "N[" b "," n "]" => cirOneWeightFluxJetNorm (T := T) hν hr b n
local notation "R[" b "," n "]" => RealizesCIRFluxPair (T := T) hν hr b n

private theorem combineTwoFluxJets (n : ℕ) {B : ℝ}
    (x : X[false,n+1]) (y : X[true,n]) (hx : N[false,n+1] x ≤ B) (hy : N[true,n] y ≤ B)
    (he : ∀ (d : Fin (n+1)) (i : ℤ), A[false,n+1] x d.castSucc i =
        cirBochnerFluxData_restrictHeavy hν hr (i : ℝ) (A[true,n] y d i)) :
    ∃ U : P[n], U.val = (x,y) ∧ cirPairedFluxJetNorm hν hr n U ≤ B :=
  by
    refine ⟨⟨(x,y),?_⟩,rfl,max_le hx hy⟩
    refine Set.mem_iInter₂.mpr ?_
    rintro _ ⟨⟨d,i⟩,rfl⟩
    exact sub_eq_zero.mpr (he d i)

/-- Two jets of normalized components, exactly realized in each uniform flux
space, determine a single source in the native norm of the inverse. -/
theorem exists_cirPairedFluxJet_of_coordinates (n : ℕ)
    {f₀ g₀ : Y[false]} {f₁ g₁ : Y[true]} {B₀ B₁ C₀ C₁ : ℝ}
    (hf : IsCIRTwoWeightPivotJet f₀ f₁ n B₀ B₁) (hg : IsCIRTwoWeightPivotJet g₀ g₁ n C₀ C₁)
    (x : X[false,n+1]) (y : X[true,n]) (hx : N[false,n+1] x ≤ B₀+C₀) (hy : N[true,n] y ≤ B₁+C₁)
    (ex : R[false,n+1] x f₀ g₀) (ey : R[true,n] y f₁ g₁) :
    ∃ U : P[n], cirPairedFluxJetNorm hν hr n U ≤ max (B₀+C₀) (B₁+C₁) ∧
      R[false,n+1] U.val.1 f₀ g₀ ∧ R[true,n] U.val.2 f₁ g₁ := by
  have he (d : Fin (n+1)) (i : ℤ) :
      A[false,n+1] x d.castSucc i =
        cirBochnerFluxData_restrictHeavy hν hr (i : ℝ) (A[true,n] y d i) := by
    have e := cirBochnerFluxData_restrictHeavy_bochnerPair hν hr i _ _ _ _
      (hf.agree i d.val (Nat.le_of_lt_succ d.isLt)) (hg.agree i d.val (Nat.le_of_lt_succ d.isLt))
    exact (ex i d.castSucc).trans (e.symm.trans (congrArg
      (cirBochnerFluxData_restrictHeavy hν hr (i : ℝ)) (ey i d).symm))
  obtain ⟨U,hU,hN⟩ := combineTwoFluxJets hν hr n x y
    (hx.trans (le_max_left _ (B₁+C₁))) (hy.trans (le_max_right _ _)) he
  refine ⟨U,hN,?_⟩
  exact (congrArg (fun p : X[false,n+1] × X[true,n] =>
    R[false,n+1] p.1 f₀ g₀ ∧ R[true,n] p.2 f₁ g₁) hU).mpr ⟨ex,ey⟩

end DufetelleMath.MathematicalFinance
