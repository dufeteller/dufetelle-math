/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyPriceCoordinate

/-! Read the physical price graph coordinate directly from its uniform family. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 110000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 20000
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private abbrev stateWeakType {X : Type} (_ : NormedAddCommGroup X) := X

attribute [local instance] cirTimeEnergyPriceCoordinateGraphGroup cirTimeEnergyPriceCoordinateGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

noncomputable abbrev cirWeakEnergyJet (n : ℕ) : Type :=
  stateWeakType (cirUniformTimeEnergyPriceNormedGroup (zero_lt_one.trans hν) hr hT heavy n)

noncomputable abbrev cirEnergyJetGraph (j : ℤ) : Type :=
  ↥(timeContinuousImageGraph hT (cirClosedEnergyGraph_component ν rate
    (cirEnergyMeasure ν rate (j : ℝ) heavy) 0))

noncomputable abbrev cirEnergyJetCoord (n : ℕ) (i : Fin (n+1)) (j : ℤ)
    (u : cirWeakEnergyJet hν hr hT heavy n) : cirEnergyJetGraph (ν := ν) (rate := rate) hT heavy j :=
  ((u.val.val i).val.val j)

noncomputable abbrev cirEnergyJetObserve (n : ℕ) (i : Fin (n+1)) (j : ℤ)
    (u : cirWeakEnergyJet hν hr hT heavy n) : cirEnergyJetGraph (ν := ν) (rate := rate) hT heavy j :=
  cirUniformTimeEnergyPriceCoordinate hν hr hT heavy n i j u

theorem cirUniformTimeEnergyPriceCoordinate_apply (n : ℕ) (i : Fin (n+1)) (j : ℤ)
    (u : cirWeakEnergyJet hν hr hT heavy n) :
    cirEnergyJetObserve hν hr hT heavy n i j u = cirEnergyJetCoord hν hr hT heavy n i j u := rfl

end DufetelleMath.MathematicalFinance

/-! Assemble a weak time-energy jet from compatible local energy coordinates. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 160000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 32000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformTimePriceJetGraphGroup cirUniformTimePriceJetGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "S[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G[" j "]" => cirEnergyJetGraph (ν := ν) (rate := rate) hT heavy j
local notation "X[" s "]" => cirWeakEnergyJet hν hr hT heavy s

private noncomputable abbrev stateFamily : Type :=
  ↥(cirUniformTimeEnergyFamily ν₀ hr hT heavy)

local notation "K" => stateFamily hν hr hT heavy

private noncomputable abbrev explicitJetNorm {X : Type} (G : NormedAddCommGroup X) (x : X) : ℝ :=
  letI : NormedAddCommGroup X := G
  ‖x‖

/-- The uniform weak price-jet norm induced by the compatible families. -/
noncomputable abbrev cirEnergyJetNorm (n : ℕ) (u : X[n]) : ℝ :=
  explicitJetNorm (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT heavy n) u

private noncomputable abbrev stateWeakValue (j : ℤ) (φ : cirInteriorTests) (u : G[j]) :=
  (cirPriceValueTest ν₀ hr (j : ℝ) heavy φ).compLpL 2 τ u.val.2

private noncomputable abbrev stateWeakDerivative (j : ℤ) (φ : cirInteriorTests) (u : G[j]) :=
  (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy φ).compLpL 2 τ u.val.2

local notation "V[" j "," φ "," u "]" => stateWeakValue hν hr hT heavy j φ u
local notation "D[" j "," φ "," u "]" => stateWeakDerivative hν hr hT heavy j φ u

private theorem uniformJetLocalTest_eq (j : ℤ) (φ : cirInteriorTests) (a b : K) (u v : G[j])
    (ha : a.val.val j = u) (hb : b.val.val j = v)
    (hWeak : V[j,φ,u] = D[j,φ,v]) :
    cirUniformTimeEnergyPriceTest ν₀ hr hT heavy (j,φ) a =
      cirUniformTimeEnergyWeakDerivativeTest ν₀ hr hT heavy (j,φ) b := by
  cases ha
  cases hb
  exact hWeak

/-- The uniform price space assembles local energy coordinates satisfying the
center and weak derivative identities, with the original uniform bound. -/
theorem exists_cirUniformTimeEnergyPriceSpace_of_local_tests (n : ℕ)
    (u : ∀ _i : Fin (n+1), ∀ j : ℤ, G[j]) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i j, ‖u i j‖ ≤ B)
    (hCenter : ∀ i j k, cirTimeEnergy_changeCenter ν₀ hr hT heavy j k (u i j) = u i k)
    (hWeak : ∀ (i : Fin n) (j : ℤ) (φ : cirInteriorTests),
      V[j,φ,u i.succ j] = D[j,φ,u i.castSucc j]) :
    ∃ U : X[n], cirEnergyJetNorm hν hr hT heavy n U ≤ B ∧ ∀ i j, cirEnergyJetCoord hν hr hT heavy n i j U = u i j := by
  have hFamily (i : Fin (n+1)) :=
    exists_cirUniformTimeEnergyFamily_of_bound ν₀ hr hT heavy (u i) hB (hBound i) (hCenter i)
  let U (i : Fin (n+1)) : K := (hFamily i).choose
  have hU (i : Fin (n+1)) := (hFamily i).choose_spec.1
  have hCoord (i : Fin (n+1)) (j : ℤ) : (U i).val.val j = u i j := (hFamily i).choose_spec.2 j
  have hTests (i : Fin n) (p : ℤ × cirInteriorTests) :
      cirUniformTimeEnergyPriceTest ν₀ hr hT heavy p (U i.succ) =
        cirUniformTimeEnergyWeakDerivativeTest ν₀ hr hT heavy p (U i.castSucc) := by
    obtain ⟨j,φ⟩ := p
    exact uniformJetLocalTest_eq hν hr hT heavy j φ (U i.succ) (U i.castSucc)
      (u i.succ j) (u i.castSucc j) (hCoord i.succ j) (hCoord i.castSucc j) (hWeak i j φ)
  have h := exists_cirUniformTimeEnergyPriceSpace_of_bound ν₀ hr hT heavy n U hB hU hTests
  let W : X[n] := h.choose
  refine ⟨W,h.choose_spec.1,fun i j => ?_⟩
  exact (congrArg (fun v : K => v.val.val j) (h.choose_spec.2 i)).trans (hCoord i j)

end DufetelleMath.MathematicalFinance
