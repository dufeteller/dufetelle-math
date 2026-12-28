/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarMarginalInverse
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! The scalar marginal inverse on the factor-constant CIR energy graph. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6250000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirScalarInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirScalarInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "G" => (cirConstantMarginalGraph hν hr j false : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "Y" => (G →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "S" => (cirClosedEnergyMarginal hν hr j false).comp (K).subtypeL
local notation "D" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K).subtypeL

noncomputable local instance cirScalarInverseFixedGroup : NormedAddCommGroup G :=
  (K).normedAddCommGroup

noncomputable local instance cirScalarInverseFixedSpace : NormedSpace ℝ G :=
  (K).normedSpace

local notation "J" => cirScalarMarginalMass hν hr j

theorem isInvertible_cirScalarMarginalEvolution_of_garding (hT : 0 ≤ T)
    (coeff : C(Icc (0 : ℝ) T,B × B × B × B)) {m b q : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hprincipal : ∀ t, ∀ᵐ x ∂w, m ≤ (coeff t).1 x)
    (hcross : ∀ t, ‖(coeff t).2.1‖+‖(coeff t).2.2.1‖ ≤ b)
    (hreaction : ∀ t, ‖(coeff t).2.2.2‖ ≤ q) :
    (cirScalarMarginalEvolution hν hr j hT coeff).IsInvertible := by
  exact Exists.imp (fun _ h => And.left h) (exists_cirScalarMarginalClassEquiv hν hr j hT coeff hm hb hq hprincipal hcross hreaction)

end DufetelleMath.MathematicalFinance
