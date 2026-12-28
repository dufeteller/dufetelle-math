/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCurrentRestriction

/-! The compensated local forms agree on divided tests. Both the
vertical shift and the additional time potential are retained. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "H[" b "]" => (Lp ℝ 2 (μ[b]) : Type)
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 0
local notation "X[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 1
local notation "Y[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 2
local notation "M[" b "]" => cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) b false
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate (μ[b]) : Type)
local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
  (cirMovingWeight_le hν hr (j:ℝ))
local notation "ac" => cirMovingWeight_ac hν hr (j:ℝ)
local notation "co" => cirClosedEnergyGraph_restrictMeasure_component_ae ν rate
  ENNReal.one_ne_top (cirMovingWeight_le hν hr (j:ℝ))

variable (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
local notation "G[" b "]" => cirMovingClosedVerticalGradient hν hr (j:ℝ) b α
local notation "F[" b "]" => cirMovingLocalCurrent hν hr j b s ξ d α
local notation "T[" b "]" => cirMovingAffineDrift hν hr (j:ℝ) b d
local notation "test[" b "]" => cirInteriorTestOnGraph ν rate (μ[b])
local notation "T₀[" v "]" => test[false] v
local notation "T₁[" v "]" => test[true] (cirHeavyDividedInteriorTest v)
local notation "P[" b "]" => cirMovingTailPotential hν hr (j:ℝ) b
local notation "A[" b "]" => cirMovingLocalForm hν hr j b s ξ d α
local notation "U[" b "]" => cirMovingPriceCorrection hν hr (j:ℝ) b d
local notation "Z[" b "]" => cirMovingClosedVerticalGradient hν hr (j:ℝ) b (-α)
local notation "W[" b "]" => cirMovingFactorCorrection hν hr (j:ℝ) b

theorem cirMovingLocalForm_dividedTest (u : V[true]) (v : cirInteriorTests) :
    A[false] (Q u) (T₀[v]) = A[true] u (T₁[v]) := by
  have hx := cirMovingWeight_inner hν hr (j:ℝ) _ _ _ _
    (cirMovingLocalCurrent_restrict hν hr j s ξ d α u)
    (cirMovingDividedTest_horizontal hν hr (j:ℝ) d v)
  have hy := cirMovingWeight_inner hν hr (j:ℝ) _ _ _ _
    (cirMovingVertical_restrict hν hr j α u)
    (cirMovingDividedTest_vertical hν hr (j:ℝ) α v)
  rw [cirMovingLocalForm_apply,cirMovingLocalForm_apply,hx,hy]

theorem cirMovingTailPotential_dividedTest (u : V[true]) (v : cirInteriorTests) :
    P[false] (Q u) (T₀[v]) = P[true] u (T₁[v]) :=
  cirMovingWeight_inner hν hr (j:ℝ) _ _ _ _ (cirMovingMass_restrict hν hr j u)
    (cirMovingDividedTest_mass hν hr (j:ℝ) v)

section Heavy
variable (ha : 0 ≤ α) (hb : α ≤ rate/4)
local notation "B₁" => cirMovingCorrectedForm hν hr j true s ξ d α ha hb
local notation "H₁" => cirMovingHorizontalCurrent hν hr j true s ξ d α ha hb

omit [IsLocallyFiniteMeasure (μ[false])] in
theorem cirMovingLocalForm_heavy (u v : V[true]) : A[true] u v = B₁ u v := by
  have he : H₁ u = F[true] u := by
    change s.halfMap (μ[true]) (X[true] u-0) + s.crossMap (μ[true]) ξ (G[true] u) +
      T[true] u - 0 = _
    rw [sub_zero,sub_zero]
    rfl
  rw [cirMovingLocalForm_apply,cirMovingCorrectedForm_apply,he]

theorem cirMovingLocalCompensated_dividedTest (L : ℝ) (u : V[true]) (v : cirInteriorTests) :
    (A[false] + (L/2) • P[false]) (Q u) (T₀[v]) =
      (B₁ + (L/2) • P[true]) u (T₁[v]) := by
  simp only [add_apply,smul_apply]
  rw [cirMovingLocalForm_dividedTest,cirMovingTailPotential_dividedTest,
    cirMovingLocalForm_heavy hν hr j s ξ d α ha hb]
end Heavy

end DufetelleMath.MathematicalFinance
