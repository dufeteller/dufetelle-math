/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.GardingFormPerturbation
import DufetelleMath.MathematicalFinance.CIRSpatialCoefficientPerturbation

/-! Stability of the local CIR Gårding estimate for frozen coefficients. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalGardingPerturbedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalGardingPerturbedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- A common bounded-coefficient perturbation small enough in the local
CIR form estimate leaves at least half the original Gårding margin. -/
theorem cirLocalSpatialForm_garding_of_coefficient_perturbation
    (b₀ b₁ : B × B × B) (L₀ L₁ σ₀ σ₁ q₀ q₁ : B) {M δ κ β : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hb : ‖b₀‖ ≤ M) (hL : ‖L₁‖ ≤ M)
    (hbδ : ‖b₁-b₀‖ ≤ δ) (hLδ : ‖L₁-L₀‖ ≤ δ) (hσδ : ‖σ₁-σ₀‖ ≤ δ) (hqδ : ‖q₁-q₀‖ ≤ δ)
    (hsmall : cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
      (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) M*δ ≤ κ/2)
    (hG : ∀ u : V, κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy
      b₀.1 b₀.2.1 b₀.2.2 L₀ σ₀ q₀ u u+β*‖S u‖^2) (u : V) :
    κ/2*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy b₁.1 b₁.2.1 b₁.2.2 L₁ σ₁ q₁ u u+β*‖S u‖^2 := by
  let A := cirLocalSpatialForm hν hr ξ j heavy b₀.1 b₀.2.1 b₀.2.2 L₀ σ₀ q₀
  let B₁ := cirLocalSpatialForm hν hr ξ j heavy b₁.1 b₁.2.1 b₁.2.2 L₁ σ₁ q₁
  have hdiff : ‖B₁-A‖ ≤ κ/2 := (norm_cirLocalSpatialForm_sub_le hν hr ξ j heavy b₀ b₁ L₀ L₁
    σ₀ σ₁ q₀ q₁ hM hδ hb hL hbδ hLδ hσδ hqδ).trans hsmall
  have h := garding_of_spatialForm_perturbation S A B₁ hG hdiff u
  rwa [show κ-κ/2 = κ/2 by ring] at h

end DufetelleMath.MathematicalFinance
