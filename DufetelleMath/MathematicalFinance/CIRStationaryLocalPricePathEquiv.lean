/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryBochnerPhysicalBudget
import Foundations.Analysis.ContinuousLinearInverseBudget

/-! A stationary local inverse bundled with the graph equivalence and operator norm. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirStationaryPathEquivGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirStationaryPathEquivGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "Y" => (Lp (V →L[ℝ] ℝ) 2 τ : Type)
local notation "P" => cirPriceCoefficientLiftWeight hν hr j heavy
local notation "vscore" => cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy
local notation "H" => cirHardyMultiplierBudget ν rate false

/-- The order-zero stationary path inverse is a continuous linear
isomorphism whose inverse has the same bound at every price center. -/
theorem exists_cirStationaryLocalPricePathEquiv (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a D c L q : C(Θ,B₀)) {κ β M : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β) (hM : 1 ≤ M)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M)
    (hG : ∀ t (u : V), κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy
      (P (a t)) (P (D t)) (P (c t)) (P (L t)) vscore (P (q t)) u u+β*‖S u‖^2) :
    let lift := cirBochnerPriceCoefficientWeight hν hr j heavy hT
    let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT
    let A := zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false
      (lift a) (lift D) (lift c) (lift L) σ (lift q) 0)
    let D₀ := cirLocalFluxCoefficientBudget ν rate*M*(1+Real.sqrt (rate/ν)*H*M)+(ξ^2/2)*(1+H*M)+M
    let K₀ := max (Real.exp ((2*β)*T₀)/κ) (1+D₀*Real.exp ((2*β)*T₀)/κ)
    ∃ E : G ≃L[ℝ] Y, E.toContinuousLinearMap = A ∧ ‖E.symm.toContinuousLinearMap‖ ≤ K₀ := by
  intro lift σ A D₀ K₀
  have h : A.IsInvertible ∧ ∀ u, ‖u‖ ≤ K₀*‖A u‖ :=
    cirStationaryLocalPricePathInverse_uniform_bound hν hr ξ j heavy hT hT₀ a D c L q hκ hβ hM hb hL hq hG
  have hK : 0 ≤ K₀ := (div_nonneg (Real.exp_nonneg _) hκ.le).trans (le_max_left _ _)
  exact exists_equiv_inverse_norm_le A h.1 hK h.2

end DufetelleMath.MathematicalFinance
