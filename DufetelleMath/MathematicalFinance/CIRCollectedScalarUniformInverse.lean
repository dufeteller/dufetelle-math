/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarPricePathBudgets
import DufetelleMath.MathematicalFinance.CIRScalarMarginalUniformInverse

/-! Uniform initial-interval estimate for the actual scalar marginal path. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCollectedScalarUniformGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCollectedScalarUniformGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "V" => (K : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "J" => cirScalarMarginalMass hν hr j

noncomputable local instance cirCollectedScalarUniformFixedGroup : NormedAddCommGroup V := (K).normedAddCommGroup
noncomputable local instance cirCollectedScalarUniformFixedSpace : NormedSpace ℝ V := (K).normedSpace

/-- The factor-marginal inverse on the physical price path has a budget
independent of the price center and of the length of the initial interval. -/
theorem exists_cirCollectedScalarEvolutionEquiv_uniform_bound (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a b L q : C(Θ,B)) {aMin aMax bMax LMax qMax : ℝ}
    (haMin : 0 < aMin) (haMax : 0 ≤ aMax) (hbMax : 0 ≤ bMax) (hLMax : 0 ≤ LMax) (hqMax : 0 ≤ qMax)
    (ha : ∀ t, ∀ᵐ x ∂w, aMin ≤ a t x) (hA : ∀ t, ‖a t‖ ≤ aMax)
    (hB : ∀ t, ‖b t‖ ≤ bMax) (hL : ∀ t, ‖L t‖ ≤ LMax) (hQ : ∀ t, ‖q t‖ ≤ qMax) :
    let m := aMin/2
    let A₀ := aMax/2
    let B₀ := bMax+LMax*A₀
    let Q₀ := qMax+LMax*bMax
    let k := m+B₀^2/m+2*Q₀
    let bound := max (Real.exp (k*T₀)/(m/2)) (1+(A₀+B₀+Q₀)*Real.exp (k*T₀)/(m/2))
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ,
      E.toContinuousLinearMap = cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a b L q) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ bound := by
  intro m A₀ B₀ Q₀ k bound
  let coeff := cirCollectedScalarPricePath j a b L q
  have hbudget := cirCollectedScalarPricePath_budgets (j := j) a b L q haMin haMax hbMax hLMax hqMax ha hA hB hL hQ
  have hm : 0 < m := hbudget.1
  have hb : 0 ≤ B₀ := hbudget.2.1
  have hq : 0 ≤ Q₀ := hbudget.2.2.1
  have hprincipal (t : Θ) : ∀ᵐ x ∂w, m ≤ (coeff t).1 x := hbudget.2.2.2.1 t
  have hcross (t : Θ) : ‖(coeff t).2.1‖+‖(coeff t).2.2.1‖ ≤ B₀ := hbudget.2.2.2.2.1 t
  have hreaction (t : Θ) : ‖(coeff t).2.2.2‖ ≤ Q₀ := hbudget.2.2.2.2.2 t
  have hA₀ : 0 ≤ A₀ := div_nonneg haMax (by norm_num)
  have hA₁ (t : Θ) : ‖(coeff t).1‖ ≤ A₀ := by
    change ‖(1/2 : ℝ) • a t‖ ≤ aMax/2
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith only [hA t]
  refine exists_cirScalarMarginalClassEquiv_uniform_bound hν hr j hT hT₀ coeff
    (m := m) (A₀ := A₀) (B₀ := B₀) (Q₀ := Q₀) hm hA₀ hb hq ?_ ?_ ?_ ?_
  · exact hprincipal
  · exact hA₁
  · exact hcross
  · exact hreaction

end DufetelleMath.MathematicalFinance
