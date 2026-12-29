/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingReferenceTilt
import DufetelleMath.MathematicalFinance.CIRMovingClippedTilt

/-! Bounded factor profiles lift to the full energy graph with zero price derivative. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
open scoped Topology
variable {ν rate a : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "η" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ν₀" => zero_lt_one.trans hν
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μe : Type)
local notation "Φ" => (fun b y : ℝ => Real.exp (b*y/2))

attribute [local instance] cirFactorMultiplierGraphGroup cirFactorMultiplierGraphSpace
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe

include hν hr in
theorem exists_cirGraph_constant_components :
    ∃ u : V, ∀ᵐ z ∂μe, S 0 u z = 1 ∧ u.val z 0 = 1 ∧ u.val z 1 = 0 ∧ u.val z 2 = 0 := by
  obtain ⟨u,h₀,h₁,h₂⟩ := exists_cirClosedEnergyGraph_constant_one hν hr j heavy
  have hc (i : Fin 3) : S i u =ᵐ[μe] fun z => u.val z i :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).coeFn_compLpL u.val
  refine ⟨u,?_⟩
  filter_upwards [h₀,hc 0,hc 1,hc 2,Lp.coeFn_zero ℝ 2 μe] with z hz h0 h1 h2 h3
  rw [← h0,← h1,← h2,h₁,h₂,h3]
  exact ⟨hz,hz,rfl,rfl⟩

private theorem factor_pair_axis (b c : ℝ) (v : E) (hv : v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0) :
    b • v + c • PiLp.single 2 (2 : Fin 3) (1 : ℝ) = WithLp.toLp 2 ![b,0,c] := by
  ext i
  change b * v i + c * (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i = ![b,0,c] i
  fin_cases i <;> simp [hv.1,hv.2.1,hv.2.2]

include hν hr in
theorem exists_cirGraph_bounded_factor (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B C : ℝ}
    (hB : ∀ y, ‖b y‖ ≤ B) (hC : ∀ y, ‖deriv b y‖ ≤ C) :
    ∃ u : V, u.val =ᵐ[μe] cirFactorPair b (fun y => deriv b y * Real.sqrt y) := by
  obtain ⟨u,hu⟩ := exists_cirGraph_constant_components hν hr j heavy
  have h₀ : ∀ᵐ z ∂μe, ‖b z.2‖ ≤ B := ae_of_all _ fun z => hB z.2
  have h₁ : ∀ᵐ z ∂μe, ‖deriv b z.2‖ ≤ C := ae_of_all _ fun z => hC z.2
  refine ⟨cirClosedEnergyGraph_mulFactor hν hr j heavy b hb h₀ h₁ u,?_⟩
  refine (cirClosedEnergyGraph_mulFactor_ae hν hr j heavy b hb h₀ h₁ u).trans ?_
  filter_upwards [hu] with z hz
  rw [hz.1,mul_one]
  exact factor_pair_axis _ _ _ hz.2

end DufetelleMath.MathematicalFinance
