/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarPricePathBudgets
import DufetelleMath.MathematicalFinance.CIRScalarMarginalIsInvertible

/-! Invertibility of the scalar price equation on the collected physical path. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirCollectedScalarGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCollectedScalarGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B" => (Lp ℝ ⊤ w : Type)

local notation "K" => cirConstantMarginalGraph hν hr j false

noncomputable local instance cirCollectedScalarFixedGroup : NormedAddCommGroup (K : Type) := (K).normedAddCommGroup
noncomputable local instance cirCollectedScalarFixedSpace : NormedSpace ℝ (K : Type) := (K).normedSpace

/-- The factor-marginal scalar block has its weak Gårding inverse when
the principal coefficient is uniformly positive and the lower orders are bounded. -/
theorem isInvertible_cirCollectedScalarEvolution (hT : 0 ≤ T) (a b L q : C(Θ,B))
    {m cross react : ℝ} (hm : 0 < m) (hcross : 0 ≤ cross) (hreact : 0 ≤ react)
    (hprincipal : ∀ t, ∀ᵐ x ∂w, m ≤ (cirCollectedScalarPricePath j a b L q t).1 x)
    (hcross' : ∀ t, ‖(cirCollectedScalarPricePath j a b L q t).2.1‖+
      ‖(cirCollectedScalarPricePath j a b L q t).2.2.1‖ ≤ cross)
    (hreact' : ∀ t, ‖(cirCollectedScalarPricePath j a b L q t).2.2.2‖ ≤ react) :
    (cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a b L q)).IsInvertible := by
  exact isInvertible_cirScalarMarginalEvolution_of_garding hν hr j hT
    (cirCollectedScalarPricePath j a b L q) hm hcross hreact hprincipal hcross' hreact'

/-- The light scalar block is invertible under the physical price envelope. -/
theorem isInvertible_cirCollectedScalarEvolution_of_priceEnvelope (hT : 0 ≤ T) (a b L q : C(Θ,B))
    {aMin aMax bMax LMax qMax : ℝ} (haMin : 0 < aMin) (haMax : 0 ≤ aMax) (hbMax : 0 ≤ bMax)
    (hLMax : 0 ≤ LMax) (hqMax : 0 ≤ qMax)
    (ha : ∀ t, ∀ᵐ x ∂w, aMin ≤ a t x) (hA : ∀ t, ‖a t‖ ≤ aMax)
    (hB : ∀ t, ‖b t‖ ≤ bMax) (hL : ∀ t, ‖L t‖ ≤ LMax) (hQ : ∀ t, ‖q t‖ ≤ qMax) :
    (cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a b L q)).IsInvertible := by
  have h := cirCollectedScalarPricePath_budgets a b L q haMin haMax hbMax hLMax hqMax ha hA hB hL hQ
  exact isInvertible_cirCollectedScalarEvolution hν hr j hT a b L q h.1 h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

end DufetelleMath.MathematicalFinance
