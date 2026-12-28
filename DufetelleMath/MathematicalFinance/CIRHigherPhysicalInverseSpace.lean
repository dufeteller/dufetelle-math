/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxJetSources
import DufetelleMath.MathematicalFinance.CIRPhysicalJetAssembly

/-! The native two-weight physical inverse on an initial horizon. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (T₀ : ℝ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀

local notation "X[" t "," n "]" => ↥(cirTwoWeightFluxPriceSpace (T := (t).val) hν hr n)
local notation "G[" t "," n "]" => (cirPhysicalInputStructure (T := (t).val) hν hr n).1
local notation "D[" t "," n "]" => (cirPhysicalInputStructure (T := (t).val) hν hr n).2
local notation "L[" t "," n "]" => cirPhysicalLightInput (T := (t).val) hν hr n
local notation "H[" t "," n "]" => cirPhysicalHeavyInput (T := (t).val) hν hr n

/-- The physical inverse acts on the native compatible weak flux space. Its light jet
has one more price derivative than the heavy jet, for both data and solutions. -/
def HasCIRHigherPhysicalInverse (n : ℕ)
    (P : ∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val) : Prop :=
  @HasCIRPhysicalJetInverse ν rate hν hr T₀ _ _ n P (fun t => X[t,n])
    (fun t => G[t,n]) (fun t => D[t,n]) (fun t => L[t,n]) (fun t => H[t,n])

/-- The native weak flux and state spaces realize the simultaneous bandwise inverse. -/
theorem hasCIRHigherPhysicalInverse_of_system (n : ℕ)
    (P : ∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
    (hs : CIRPhysicalJetSystem hν hr T₀ n P) :
    HasCIRHigherPhysicalInverse hν hr T₀ n P :=
  @hasCIRPhysicalJetInverse_of_system ν rate hν hr T₀ _ _ n P (fun t => X[t,n])
    (fun t => G[t,n]) (fun t => D[t,n]) (fun t => L[t,n]) (fun t => H[t,n])
    hs (fun t => cirPhysicalJetSources_of_weakFlux (T := t.val) hν hr n)

end DufetelleMath.MathematicalFinance
