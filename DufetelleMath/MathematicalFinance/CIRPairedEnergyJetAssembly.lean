/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightTimeEnergyPriceSpace
import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightPriceJets
import DufetelleMath.MathematicalFinance.CIRUniformPhysicalPriceJet
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetExt

/-! Assemble compatible smooth physical solutions in the common two-weight time-energy space. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirWeightPriceJetGraphGroup cirWeightPriceJetGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "X[" n "]" => cirWeakEnergyJet hν hr hT false (n+1)
local notation "Y[" n "]" => cirWeakEnergyJet hν hr hT true n
local notation "P[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" b "," j "]" => cirEnergyMeasure ν rate (j : ℝ) b
local notation "Z[" b "," j "]" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) b j
local notation "E[" b "," j "]" => cirJetTrace (ν := ν) (rate := rate) hT b j
local notation "O[" b "," j "," g "]" => cirJetOrbit hν hr b j g
local notation "W[" b "," n "," i "," j "," u "]" => cirEnergyJetCoord hν hr hT b n i j u

/-- Compatible local solutions at both weights and all centers assemble in the common weak price space. -/
theorem exists_cirTwoWeightTimeEnergyPriceSpace_of_orbits (n : ℕ)
    (g₀ : ∀ j : ℤ, Z[false,j]) (g₁ : ∀ j : ℤ, Z[true,j])
    (hSmooth₀ : ∀ j : ℤ, ContDiff ℝ (n+1 : ℕ) O[false,j,g₀ j])
    (hSmooth₁ : ∀ j : ℤ, ContDiff ℝ n O[true,j,g₁ j])
    (hCenter₀ : ∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j) = g₀ k)
    (hCenter₁ : ∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k true (g₁ j) = g₁ k)
    (hμ : ∀ j : ℤ, μ[false,j] ≤ (1 : ℝ≥0∞) • μ[true,j])
    (hMatch : ∀ j : ℤ, (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top (hμ j)).compLpL 2 τ
      (g₁ j).val.1 = (g₀ j).val.1) {B : ℝ} (hB : 0 ≤ B)
    (hBound₀ : ∀ (j : ℤ) (i : Fin ((n+1)+1)), ‖iteratedDeriv i.1 O[false,j,g₀ j] 0‖ ≤ B)
    (hBound₁ : ∀ (j : ℤ) (i : Fin (n+1)), ‖iteratedDeriv i.1 O[true,j,g₁ j] 0‖ ≤ B) :
    ∃ U : P[n], cirPairedEnergyJetNorm hν hr hT n U ≤ Real.sqrt 2*B ∧
      (∀ (i : Fin ((n+1)+1)) (j : ℤ), W[false,n+1,i,j,U.val.1] = E[false,j] (iteratedDeriv i.1 O[false,j,g₀ j] 0)) ∧
      (∀ (i : Fin (n+1)) (j : ℤ), W[true,n,i,j,U.val.2] = E[true,j] (iteratedDeriv i.1 O[true,j,g₁ j] 0)) := by
  have h₀ := exists_cirUniformPhysicalPriceJet_of_orbits hν hr hT false (n+1) g₀ hSmooth₀ hCenter₀ hB hBound₀
  have h₁ := exists_cirUniformPhysicalPriceJet_of_orbits hν hr hT true n g₁ hSmooth₁ hCenter₁ hB hBound₁
  let w₀ : X[n] := h₀.choose
  let w₁ : Y[n] := h₁.choose
  have hCoordinate₀ (i : Fin ((n+1)+1)) (j : ℤ) :=
    (cirUniformTimeEnergyPriceCoordinate_apply hν hr hT false (n+1) i j w₀).trans (h₀.choose_spec.2 i j)
  have hCoordinate₁ (i : Fin (n+1)) (j : ℤ) :=
    (cirUniformTimeEnergyPriceCoordinate_apply hν hr hT true n i j w₁).trans (h₁.choose_spec.2 i j)
  have he (z : Fin (n+1) × ℤ) : cirEnergyJetObserve hν hr hT false (n+1) z.1.castSucc z.2 w₀ =
      cirTimeEnergy_restrictHeavy hν hr (z.2 : ℝ) hT (cirEnergyJetObserve hν hr hT true n z.1 z.2 w₁) := by
    obtain ⟨i,j⟩ := z
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.isLt
    have h₀' : ContDiff ℝ i.1 O[false,j,g₀ j] := (hSmooth₀ j).of_le (by exact_mod_cast hi.trans (Nat.le_succ n))
    have h₁' : ContDiff ℝ i.1 O[true,j,g₁ j] := (hSmooth₁ j).of_le (by exact_mod_cast hi)
    have h := cirTimeEnergy_restrictHeavy_priceJet hν hr hT (j : ℝ) (g₀ j) (g₁ j) (hμ j) (hMatch j) h₀' h₁'
    exact (hCoordinate₀ i.castSucc j).trans (h.symm.trans
      (congrArg (cirTimeEnergy_restrictHeavy hν hr (j : ℝ) hT) (hCoordinate₁ i j).symm))
  have h := exists_cirTwoWeightTimeEnergyPriceSpace_of_bound hν hr hT n w₀ w₁ h₀.choose_spec.1 h₁.choose_spec.1 he
  let U : P[n] := h.choose
  have hPair : U.val = (w₀,w₁) := h.choose_spec.1
  refine ⟨U,h.choose_spec.2,?_,?_⟩
  · intro i j
    have hProj := congrArg (fun z : X[n] × Y[n] => W[false,n+1,i,j,z.1]) hPair
    exact hProj.trans (h₀.choose_spec.2 i j)
  · intro i j
    have hProj := congrArg (fun z : X[n] × Y[n] => W[true,n,i,j,z.2]) hPair
    exact hProj.trans (h₁.choose_spec.2 i j)

end DufetelleMath.MathematicalFinance
