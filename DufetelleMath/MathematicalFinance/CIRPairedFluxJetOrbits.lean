/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightFluxPriceSpace
import DufetelleMath.MathematicalFinance.CIRUniformFluxPhysicalOrbits

/-! Local paired source bounds for the inverse with the extra light derivative. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

open DufetelleMath.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 180000

namespace DufetelleMath.MathematicalFinance

private abbrev sourceOrbitEstimates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u : ℝ → V) (B : ℝ) : Prop :=
  ContDiff ℝ n u ∧ ∀ k ≤ n, ‖iteratedDeriv k u 0‖ ≤ B

private abbrev sourceFluxPivot (ν rate : ℝ) (heavy : Bool) (j : ℤ) : Type :=
  ↥(Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy))

private abbrev sourceFluxPair (ν rate T : ℝ) (heavy : Bool) (j : ℤ) : Type :=
  ↥(Lp (sourceFluxPivot ν rate heavy j × sourceFluxPivot ν rate heavy j) 2
    (volume.restrict (Ioc 0 T)))

private noncomputable abbrev sourceFluxShift {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (heavy : Bool) (j : ℤ) (f : sourceFluxPair ν rate T heavy j) :
    ℝ → sourceFluxPair ν rate T heavy j :=
  fun d => cirBochnerPriceShiftFluxPair hν hr (j : ℝ) heavy d f

private abbrev sourceCompletePred (X : Type) (S : X → Prop) (U : UniformSpace (Subtype S))
    (_ : @CompleteSpace (Subtype S) U) := S

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

/-- One weak flux jet, with a compatible family at each derivative order. -/
noncomputable abbrev cirWeakFluxJet (n : ℕ) : Type :=
  ↥(cirUniformFluxPriceSpace (T := T) (lt_trans zero_lt_one hν) hr heavy n)

/-- Read one normalized flux pair at a given order and center. -/
noncomputable abbrev cirFluxJetCoord (n : ℕ) (u : cirWeakFluxJet (T := T) hν hr heavy n)
    (i : Fin (n+1)) (j : ℤ) : sourceFluxPair ν rate T heavy j :=
  ((u.val.val i).val.val j)

private noncomputable abbrev sourceNorm {X : Type} (G : NormedAddCommGroup X) (x : X) : ℝ :=
  letI : NormedAddCommGroup X := G
  ‖x‖

end

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "L[" n "]" => cirWeakFluxJet (T := T) hν hr false (n+1)
local notation "H[" n "]" => cirWeakFluxJet (T := T) hν hr true n

private noncomputable abbrev pairedFluxPred (n : ℕ) : L[n] × H[n] → Prop :=
  sourceCompletePred _ _ _ (completeSpace_cirTwoWeightFluxPriceSpace (T := T) hν hr n)

/-- The native two-weight domain of the reinforced inverse. -/
noncomputable abbrev cirPairedFluxJet (n : ℕ) : Type :=
  Subtype (pairedFluxPred (T := T) hν hr n)

local notation "S[" n "]" => cirPairedFluxJet (T := T) hν hr n

/-- The inherited normed group of the common domain. -/
noncomputable abbrev cirPairedFluxJetGroup (n : ℕ) : NormedAddCommGroup S[n] :=
  (cirTwoWeightFluxPriceSpace (T := T) hν hr n).normedAddCommGroup

private noncomputable abbrev sourceSpace {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ (X × Y)) : NormedSpace ℝ S := S.normedSpace

local notation "P[" b "," n "]" => cirUniformFluxPriceSpace (T := T) (lt_trans zero_lt_one hν) hr b n

/-- Real scalar multiplication on the compatible submodule. -/
noncomputable abbrev cirPairedFluxJetSpace (n : ℕ) :=
  @sourceSpace (L[n]) (H[n]) (P[false,n+1]).normedAddCommGroup (P[false,n+1]).normedSpace
     (P[true,n]).normedAddCommGroup (P[true,n]).normedSpace
     (cirTwoWeightFluxPriceSpace (T := T) hν hr n)

/-- The order-zero heavy projection is linear in the two-weight data. -/
theorem isLinearMap_cirPairedFluxJetHeavy (n : ℕ) (j : ℤ) :
    letI := cirPairedFluxJetGroup (T := T) hν hr n
    letI := cirPairedFluxJetSpace (T := T) hν hr n
    IsLinearMap ℝ (fun x : S[n] => cirFluxJetCoord hν hr true n x.val.2 0 j) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The uniform norm on the common physical source. -/
noncomputable abbrev cirPairedFluxJetNorm (n : ℕ) (u : S[n]) : ℝ :=
  sourceNorm (cirPairedFluxJetGroup (T := T) hν hr n) u

private theorem combineSourceBounds {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {a : ℝ → U} {b : ℝ → V} {L₀ H₀ : ℝ}
    (h₀ : sourceOrbitEstimates (n+1) a L₀) (h₁ : sourceOrbitEstimates n b H₀) :
    sourceOrbitEstimates (n+1) a (max L₀ H₀) ∧ sourceOrbitEstimates n b (max L₀ H₀) :=
  ⟨⟨h₀.1,fun k hk => (h₀.2 k hk).trans (le_max_left L₀ H₀)⟩,
    ⟨h₁.1,fun k hk => (h₁.2 k hk).trans (le_max_right L₀ H₀)⟩⟩

/-- The reinforced source norm controls every local translation derivative
through order n+1 in the light weight and n in the heavy weight. -/
theorem cirTwoWeightFluxPriceSpace_localOrbits (n : ℕ) (u : S[n]) (j : ℤ) :
    sourceOrbitEstimates (n+1)
      (sourceFluxShift hν hr false j (cirFluxJetCoord hν hr false (n+1) u.val.1 0 j))
      (cirPairedFluxJetNorm hν hr n u) ∧
    sourceOrbitEstimates n
      (sourceFluxShift hν hr true j (cirFluxJetCoord hν hr true n u.val.2 0 j))
      (cirPairedFluxJetNorm hν hr n u) := by
  exact @combineSourceBounds (sourceFluxPair ν rate T false j) (sourceFluxPair ν rate T true j) _ _ _ _ n
    (sourceFluxShift hν hr false j (cirFluxJetCoord hν hr false (n+1) u.val.1 0 j))
    (sourceFluxShift hν hr true j (cirFluxJetCoord hν hr true n u.val.2 0 j))
    (sourceNorm (P[false,n+1]).normedAddCommGroup u.val.1)
    (sourceNorm (P[true,n]).normedAddCommGroup u.val.2)
    (cirUniformFluxPriceSpace_localOrbit (T := T) hν hr false (n+1) u.val.1 j)
    (cirUniformFluxPriceSpace_localOrbit (T := T) hν hr true n u.val.2 j)

end DufetelleMath.MathematicalFinance
