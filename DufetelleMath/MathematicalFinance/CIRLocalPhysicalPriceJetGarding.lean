/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalClassInverse
import DufetelleMath.MathematicalFinance.CIRLocalPhysicalPriceJet
import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity

/-! Local physical price jets obtained from the continuous Gårding inverse. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1660000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)

private theorem invertible_of_equiv_with_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (K : ℝ)
    (h : ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = A ∧ ∀ load, ‖E.symm load‖ ≤ K*‖load‖) : A.IsInvertible :=
  let ⟨E,hE,_⟩ := h
  ⟨E,hE⟩

/-- The continuous local Gårding inverse solves the physical flux equation
with the finite price regularity of its coefficient orbits and weak flux jet. -/
theorem exists_cirLocalPhysicalPriceJet_of_garding (hT : 0 ≤ T)
    (a D c L σ q : C(Icc (0 : ℝ) T,B)) (f : ℕ → F) (n : ℕ) {κ β : ℝ}
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : V), κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t) u u +
      β*‖cirClosedEnergyGraph_component ν rate μe 0 u‖^2)
    (hCoeff : ∀ b ∈ ({a,D,c,L,σ,q} : Set C(Icc (0 : ℝ) T,B)), ContDiff ℝ n
      (fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d (boundedBochnerTimePath hT b)))
    (hFlux : ∀ k < n, cirBochnerFluxHasWeakPriceDerivative j heavy (f k) (f (k+1))) :
    let b := boundedBochnerTimePath hT
    let A := zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (b a) (b D) (b c) (b L) (b σ) (b q) 0)
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j heavy (b L) (b σ) (f 0) 0
    ∃ g : G, A g = F₀ ∧ ContDiff ℝ n (fun d => cirZeroTracePriceShift hν hr j heavy d g) := by
  intro b A F₀
  have hex := exists_cirLocalPhysicalClassEquiv_of_continuousCoefficients hν hr ξ j heavy hT a D c L σ q hκ hβ hG
  have hInv : A.IsInvertible := invertible_of_equiv_with_bound A _ hex
  have hB (z : Lp B ⊤ τ) (hz : z ∈ ({b a,b D,b c,b L,b σ,b q} : Set (Lp B ⊤ τ))) :
      ContDiff ℝ n (fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ d z) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hCoeff a (by simp)
    · exact hCoeff D (by simp)
    · exact hCoeff c (by simp)
    · exact hCoeff L (by simp)
    · exact hCoeff σ (by simp)
    · exact hCoeff q (by simp)
  exact exists_cirLocalPhysicalEvolutionOrbit_of_weakFluxChain hν hr ξ j heavy (b a) (b D) (b c) (b L) (b σ) (b q)
    f n hB hFlux hInv

end DufetelleMath.MathematicalFinance
