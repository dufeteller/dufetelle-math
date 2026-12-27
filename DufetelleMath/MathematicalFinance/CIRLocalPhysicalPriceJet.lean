/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity

/-! Physical evolution solutions with price regularity from weak flux jets. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)

/-- The local physical inverse solves the full weighted time-graph
problem with the same weak flux-jet regularity. -/
theorem exists_cirLocalPhysicalEvolutionOrbit_of_weakFluxChain (a D c L σ q : W) (f : ℕ → F) (n : ℕ)
    (hCoeff : ∀ b ∈ ({a,D,c,L,σ,q} : Set W), ContDiff ℝ n (fun d => P d b))
    (hFlux : ∀ k < n, cirBochnerFluxHasWeakPriceDerivative j heavy (f k) (f (k+1)))
    (hInv : (zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q 0)).IsInvertible) :
    let A := zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q 0)
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j heavy L σ (f 0) 0
    ∃ g : zeroTraceTimeGraph (μ := τ) J 0, A g = F₀ ∧
      ContDiff ℝ n (fun d => cirZeroTracePriceShift hν hr j heavy d g) := by
  intro A F₀
  let g := A.inverse F₀
  have hg : A g = F₀ := hInv.self_apply_inverse F₀
  have hF := (contDiff_cirBochnerFluxPriceOrbit_of_weakDerivativeChain hν hr j heavy f n hFlux).1
  exact ⟨g,hg,contDiff_cirLocalPhysicalEvolutionOrbit hν hr ξ j heavy a D c L σ q (f 0) g n hCoeff hF hInv hg⟩

end

end DufetelleMath.MathematicalFinance
