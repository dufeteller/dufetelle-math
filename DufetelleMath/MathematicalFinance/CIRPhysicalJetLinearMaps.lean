/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetSourceMap
import DufetelleMath.MathematicalFinance.CIRPhysicalJetCausal

/-! Linear dependence and center compatibility of the selected graph solutions. -/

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

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "K[" s "," w "]" => cirJetFluxFamily (T := s) hν hr w
local notation "F[" w "," f "," j "]" => cirJetFluxAt hν hr w f j
local notation "U[" R "," f "," j "]" => ((R) j).solve F[true,f,j]
local notation "G[" j "," w "]" => cirPhysicalJetTimeGraph ν rate (j : ℝ) T w

private theorem linearGraphPair {X F G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : F →L[ℝ] G × H) {f : X → F}
    (h : IsLinearMap ℝ f) :
    IsLinearMap ℝ (fun x => (L (f x)).1) ∧ IsLinearMap ℝ (fun x => (L (f x)).2) := by
  have ha (x y : X) := (congrArg L (h.map_add x y)).trans (map_add L _ _)
  have hs (r : ℝ) (x : X) := (congrArg L (h.map_smul r x)).trans (map_smul L _ _)
  exact ⟨⟨fun x y => congrArg Prod.fst (ha x y),fun r x => congrArg Prod.fst (hs r x)⟩,
    ⟨fun x y => congrArg Prod.snd (ha x y),fun r x => congrArg Prod.snd (hs r x)⟩⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T} {B₀ B₁ : ℝ}
    (R : ∀ j, CIRPhysicalJetResolution hν hr (P j) B₀ B₁)

/-- Light component selected by the local solution map. -/
noncomputable abbrev cirJetSolvedLight (f₁ : X → K[T,true]) (j : ℤ) (x : X) : G[j,false] :=
  (U[R,f₁ x,j]).1

/-- Heavy component of the same map, including the projected light forcing. -/
noncomputable abbrev cirJetSolvedHeavy (f₁ : X → K[T,true]) (j : ℤ) (x : X) : G[j,true] :=
  (U[R,f₁ x,j]).2

local notation "L[" f "]" => cirJetSolvedLight hν hr (P := P) R f
local notation "H[" f "]" => cirJetSolvedHeavy hν hr (P := P) R f

/-- Band solutions are linear in the original data. -/
theorem cirJetSolved_linear (n : ℕ) (f₀ : X → K[T,false]) (f₁ : X → K[T,true])
    (hf : CIRPhysicalJetSources hν hr n f₀ f₁) (j : ℤ) :
    IsLinearMap ℝ (L[f₁] j) ∧ IsLinearMap ℝ (H[f₁] j) :=
  linearGraphPair (R j).solve (hf.2.1 j)

/-- Each of the selected states is compatible across the entire family of price windows. -/
theorem cirJetSolved_centered (n : ℕ) (f₀ : X → K[T,false]) (f₁ : X → K[T,true])
    (hf : CIRPhysicalJetSources hν hr n f₀ f₁) (hc : CIRPhysicalJetCentered hν hr P) (x : X) :
    (∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k false (L[f₁] j x) = L[f₁] k x) ∧
    (∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k true (H[f₁] j x) = H[f₁] k x) :=
  hc R (f₀ x) (f₁ x) (hf.1 x)

end DufetelleMath.MathematicalFinance
