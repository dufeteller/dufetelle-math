/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenReconstruction

/-! Absorb the signed reference terms while keeping the full perturbation on the left. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc[" ξ "]" => cirLocalSpatialForm hν hr ξ j false

/-- Translating the derivative by the physical divergence leaves only the
extra current to be estimated on the total state. -/
theorem cirFrozenLightEquation_withExtra (ξ a₀ : ℝ) (q c₀ w p : ℝ → ℝ)
    (a b c L r : B) (U u : V) (du : V →L[ℝ] ℝ) (center f extra : H × H)
    (ha : ∀ᵐ z ∂μ, a z = a₀) (hb : ∀ᵐ z ∂μ, b z = a₀/2 * (1 + q z.1))
    (hc : ∀ᵐ z ∂μ, c z = c₀ z.1) (hl : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1)
    (hq : Continuous q) (hc₀ : ContDiff ℝ 1 c₀)
    (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p) {M : ℝ}
    (hB : ∀ x, |q x| ≤ M ∧ |c₀ x| ≤ M ∧ |deriv c₀ x| ≤ M ∧
      |w x| ≤ M ∧ |deriv w x| ≤ M ∧ |p x| ≤ M ∧ |deriv p x| ≤ M)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hX : S[1] U = 0)
    (hcenter : R[L] center = Loc[ξ] a b c L 0 r U)
    (hpair : IsCIRLightFluxDecomposition hν hr j a₀ q c₀
      (fun x => deriv c₀ x + c₀ x * q x) w p u center (f + extra))
    (hu : du + cirFullLinearizedSpatialForm hν hr j ξ a b c L r u = R[L] f) :
    ∃ a' b' c' : B,
      (∀ᵐ z ∂μ, a' z = a z * (1+w z.1) ∧
        b' z = b z * (1+w z.1) + a z/2 * deriv w z.1 ∧ c' z = c z * (1+p z.1)) ∧
      du + Loc[ξ] a' b' c' L 0 r (U+u) + R[L] extra = 0 := by
  have ht : (du + R[L] extra) + cirFullLinearizedSpatialForm hν hr j ξ a b c L r u =
      R[L] (f + extra) := by
    rw [add_right_comm,hu,map_add]
  obtain ⟨a',b',c',he,h⟩ := IsCIRLightFluxDecomposition.frozen hν hr j ξ a₀ q c₀ w p
    a b c L r U u (du + R[L] extra) center (f + extra) ha hb hc hl hq hc₀ hw hp hB hU hX
    hcenter hpair ht
  exact ⟨a',b',c',he,(add_right_comm _ _ _).trans h⟩

end DufetelleMath.MathematicalFinance
