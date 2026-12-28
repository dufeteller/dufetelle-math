/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedMomentTraces
import DufetelleMath.MathematicalFinance.CIRScalarMomentTraceExt

/-! Linearity of the two order-zero observations in the native normed spaces. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Dates" => Icc (0 : ℝ) T
local notation "V[" n "," j "," t "," k "," u "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) k j (u).val.1).val.1 t

/-- Physical pivot of a two-weight state at one date and center. -/
def IsCIRPairedLightPivotLinear (n : ℕ) (j : ℤ) (t : Dates) : Prop :=
    letI := N[n].1
    letI := N[n].2
    IsLinearMap ℝ (fun u : X[n] => V[n,j,t,0,u])

theorem cirPairedLightPivot_isLinear (n : ℕ) (j : ℤ) (t : Dates) :
    IsCIRPairedLightPivotLinear hν hr hT n j t :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

omit [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
    [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)] in
/-- Zeroth scalar trace at one date and center. -/
def IsCIRScalarMomentReadLinear (n : ℕ) (j : ℤ) (t : Dates) : Prop :=
    letI := (cirScalarMomentStructure hT n).1
    letI := (cirScalarMomentStructure hT n).2
    IsLinearMap ℝ (cirScalarMomentRead hT n j t 0)

omit [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
    [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)] in
theorem cirScalarMomentRead_isLinear (n : ℕ) (j : ℤ) (t : Dates) :
    IsCIRScalarMomentReadLinear hT n j t :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

end DufetelleMath.MathematicalFinance
