/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetSourceMap
import DufetelleMath.MathematicalFinance.CIRPairedFluxJetOrbits

/-! Compatibility of the two physical flux projections through the common order. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 40000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

private theorem cirWeakFluxJetCoord_apply (n : ℕ) (u : cirWeakFluxJet (T := T) hν hr heavy n)
    (i : Fin (n+1)) (j : ℤ) :
    cirUniformFluxPriceCoordinate (T := T) (lt_trans zero_lt_one hν) hr heavy n i j u =
      cirFluxJetCoord hν hr heavy n u i j := rfl

end

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "S[" n "]" => cirTwoWeightFluxPriceSpace (T := T) hν hr n

local notation "F[" b "," n "," i "," j "]" =>
  cirUniformFluxPriceCoordinate (T := T) (lt_trans zero_lt_one hν) hr b n i j
local notation "R[" j "]" => cirBochnerFluxData_restrictHeavy (T := T) hν hr (j : ℝ)

private theorem pairedFluxRestricted (n : ℕ) (u : S[n]) (i : Fin (n+1)) (j : ℤ) :
    (R[j]).comp (F[true,n,i,j]) u.val.2 = F[false,n+1,i.castSucc,j] u.val.1 :=
  cirTwoWeightFluxPriceSpace_observe (T := T) hν hr n u (i,j)

/-- Agreement at the common orders, including the underlying physical flux. -/
def CIRPairedFluxOrdersAgree (n : ℕ) : Prop :=
  ∀ (u : S[n]) (i : Fin (n+1)) (j : ℤ),
    R[j] (cirFluxJetCoord hν hr true n u.val.2 i j) =
    cirFluxJetCoord hν hr false (n+1) u.val.1 i.castSucc j

/-- Restricting the heavy source gives the light source at each common derivative order. -/
theorem cirTwoWeightFluxPriceSpace_restrict_apply (n : ℕ) :
    CIRPairedFluxOrdersAgree (T := T) hν hr n := by
  intro u i j
  have h := pairedFluxRestricted (T := T) hν hr n u i j
  exact (congrArg (fun x => R[j] x) (cirWeakFluxJetCoord_apply hν hr true n u.val.2 i j).symm).trans
    (h.trans (cirWeakFluxJetCoord_apply hν hr false (n+1) u.val.1 i.castSucc j))

end DufetelleMath.MathematicalFinance

/-! Underlying physical inputs of the two-weight weak flux space. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 40000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

private noncomputable def sourceInputStructure {A D : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S : Submodule ℝ (A × D)) :
    Σ G : NormedAddCommGroup S, @NormedSpace ℝ S _ G.toSeminormedAddCommGroup :=
  ⟨S.normedAddCommGroup, S.normedSpace⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "L[" n "]" => cirWeakFluxJet (T := T) hν hr false (n+1)
local notation "H[" n "]" => cirWeakFluxJet (T := T) hν hr true n
local notation "P[" b "," n "]" => cirUniformFluxPriceSpace (T := T) (lt_trans zero_lt_one hν) hr b n
local notation "S[" n "]" => cirTwoWeightFluxPriceSpace (T := T) hν hr n
local notation "K[" w "]" => cirJetFluxFamily (T := T) hν hr w

/-- Normed group and real normed space inherited from the paired submodule. -/
noncomputable def cirPhysicalInputStructure (n : ℕ) :=
  @sourceInputStructure (L[n]) (H[n]) (P[false,n+1]).normedAddCommGroup (P[false,n+1]).normedSpace
    (P[true,n]).normedAddCommGroup (P[true,n]).normedSpace S[n]

/-- Order-zero light flux of the reinforced physical input. -/
noncomputable abbrev cirPhysicalLightInput (n : ℕ) (u : S[n]) : K[false] :=
  u.val.1.val.val 0

/-- Order-zero heavy flux of the same input. -/
noncomputable abbrev cirPhysicalHeavyInput (n : ℕ) (u : S[n]) : K[true] :=
  u.val.2.val.val 0

private theorem physicalInputsAgree (n : ℕ) (u : S[n]) (j : ℤ) :
    cirBochnerFluxData_restrictHeavy (T := T) hν hr j
      (cirJetFluxAt hν hr true (cirPhysicalHeavyInput (T := T) hν hr n u) j) =
    cirJetFluxAt hν hr false (cirPhysicalLightInput (T := T) hν hr n u) j :=
  cirTwoWeightFluxPriceSpace_restrict_apply (T := T) hν hr n u 0 j

/-- The two-weight source has linear heavy coordinates and uniform bounds
on both price orbits through the required orders. -/
def IsCIRPairedFluxSource (n : ℕ) : Prop :=
    @CIRPhysicalJetSources ν rate T hν hr _ _ _ (cirPhysicalInputStructure (T := T) hν hr n).1
      (cirPhysicalInputStructure (T := T) hν hr n).2 n
      (cirPhysicalLightInput (T := T) hν hr n) (cirPhysicalHeavyInput (T := T) hν hr n)

/-- The native input inherits the source estimates on every band and order. -/
theorem cirPhysicalJetSources_of_weakFlux (n : ℕ) :
    IsCIRPairedFluxSource (T := T) hν hr n := by
  refine ⟨physicalInputsAgree (T := T) hν hr n, ?_, ?_, ?_⟩
  · intro j
    refine @IsLinearMap.mk ℝ _ _ _
      (cirPhysicalInputStructure (T := T) hν hr n).1.toAddCommMonoid _
      (cirPhysicalInputStructure (T := T) hν hr n).2.toModule _ _ ?_ ?_
    · intro x y
      rfl
    · intro c x
      rfl
  · exact fun x j => (cirTwoWeightFluxPriceSpace_localOrbits (T := T) hν hr n x j).1
  · exact fun x j => (cirTwoWeightFluxPriceSpace_localOrbits (T := T) hν hr n x j).2

end DufetelleMath.MathematicalFinance
