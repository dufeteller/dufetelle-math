/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyFibreProduct
import DufetelleMath.MathematicalFinance.CIRPairedLightFibreBound
import DufetelleMath.MathematicalFinance.CIRPairedFibreJetRestriction

/-! Full two-weight price product for the paired physical energy jet. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "γ[" b "]" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if b then 1+y else 1))
local notation "H[" b "]" => (Lp ℝ 2 (γ[b]) : Type)
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i])) 2 τ)
local notation "P[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" b "," n "," u "]" => cirEnergyFibreSeq hν hr hT b n u

/-- The heavy pivot bound and the change of factor weight at order zero are
consequences of membership in the physical paired space. -/
theorem hasCIRTwoWeightFibreProduct_of_pair (n : ℕ) (hn : 2 ≤ n) {z : Z} {B : ℝ} (hB : 0 ≤ B)
    (hz : IsCIRScalarProductInput z (n+1) B) (u : P[n]) :
    HasCIRTwoWeightFibreProduct z J[false,n+1,u.val.1] J[true,n,u.val.2]
      (cirFactorFibreRestrictHeavy ν rate) (n+1)
      (cirLightFibreProductBound (n+1) B (cirEnergyFibreBound ν rate false * N[n,u]) N[n,u])
      (cirHeavyFibreProductBound (n+1) B (cirEnergyFibreBound ν rate true * N[n,u])) := by
  refine hasCIRTwoWeightFibreProduct_of_energy hν hr hT n hB hz u ?_ ?_
  · intro i d hd
    have e : J[false,n+1,u.val.1] i d =
        cirWeakEnergyJetSquareRootFibre hν hr hT false (n+1) u.val.1 i ⟨d,by omega⟩ :=
      cirFibreJetSeq_apply _ i (by omega)
    rw [e]
    exact norm_cirPairedEnergyJet_lightSquareRootFibre_ae hν hr hT n u i _ (hd.trans hn)
  · intro i
    have e₀ : J[false,n+1,u.val.1] i 0 =
        cirWeakEnergyJetSquareRootFibre hν hr hT false (n+1) u.val.1 i 0 :=
      cirFibreJetSeq_apply _ i (Nat.zero_le _)
    have e₁ : J[true,n,u.val.2] i 0 =
        cirWeakEnergyJetSquareRootFibre hν hr hT true n u.val.2 i 0 :=
      cirFibreJetSeq_apply _ i (Nat.zero_le _)
    rw [e₀,e₁]
    exact cirWeakEnergyJetSquareRootFibre_restrictHeavy_zero_ae hν hr hT n u i

end DufetelleMath.MathematicalFinance
