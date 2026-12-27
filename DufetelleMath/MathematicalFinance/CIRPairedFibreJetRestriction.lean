/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootFibreJetRestriction
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetAgreement

/-! A common square-root fibre at all shared orders of a pair of physical energy jets. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J[" w "]" => cirWeakEnergyJetSquareRootFibre hν hr hT w
local notation "R" => cirFactorFibreRestrictHeavy ν rate

/-- All common orders of a physical pair give a single factor profile at the two weights. -/
theorem cirWeakEnergyJetSquareRootFibre_restrictHeavy_ae
    (n : ℕ) (u : cirPairedEnergyJet hν hr hT n) (i : ℤ) :
    ∀ᵐ t ∂τ, ∀ d : Fin (n+2), R ∘ J[true] n u.val.2 i d t =ᵐ[volume]
      J[false] (n+1) u.val.1 i d.castSucc t :=
  cirWeakEnergyJetSquareRootFibre_restrictHeavy_of_eq_ae hν hr hT n u.val.1 u.val.2 i
    (cirPairedEnergyJet_restrictHeavy hν hr hT n u i)

/-- The physical square-root state is unchanged by restriction to the light factor measure. -/
theorem cirWeakEnergyJetSquareRootFibre_restrictHeavy_zero_ae
    (n : ℕ) (u : cirPairedEnergyJet hν hr hT n) (i : ℤ) :
    ∀ᵐ t ∂τ, R ∘ J[true] n u.val.2 i 0 t =ᵐ[volume] J[false] (n+1) u.val.1 i 0 t :=
  (cirWeakEnergyJetSquareRootFibre_restrictHeavy_ae hν hr hT n u i).mono fun _ ht => ht 0

end DufetelleMath.MathematicalFinance
