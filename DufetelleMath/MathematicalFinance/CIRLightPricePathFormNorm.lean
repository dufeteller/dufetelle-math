/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerContinuousFormNorm
import DufetelleMath.MathematicalFinance.CIRLightCenteredPricePathInverse

/-! Uniform physical light form budgets from scalar price coefficient bounds. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightPricePathNormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightPricePathNormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "C" => cirHardyMultiplierBudget ν rate false

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] in
/-- The factor-constant light lift preserves the coefficient norm
at every time. -/
theorem norm_cirLightPriceCoefficientPath_apply (a : C(Θ,B₀)) (t : Θ) :
    ‖cirLightPriceCoefficientPath hν hr j a t‖ = ‖a t‖ :=
  (cirLightPriceCoefficientLift hν hr j).norm_map _

/-- Either light Bochner spatial form with zero vertical score has a
bound from the scalar price envelopes, uniform in the price center and time. -/
theorem norm_cirLightBochnerForm_of_pricePaths (hT : 0 ≤ T) (complete : Bool)
    (a D c L q : C(Θ,B₀)) {M K : ℝ} (hM : 0 ≤ M)
    (hK : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j false complete‖ ≤ K)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    ‖cirBochnerTranslatedSpatialForm hν hr ξ j false complete (lift a) (lift D) (lift c) (lift L) 0 (lift q) 0‖ ≤
      K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M := by
  intro lift
  let P := cirLightPriceCoefficientPath (T := T) hν hr j
  let σ : C(Θ,B) := 0
  let A (s : W) := cirBochnerTranslatedSpatialForm hν hr ξ j false complete (lift a) (lift D) (lift c) (lift L) s (lift q) 0
  have hσ : ∀ t, ‖σ t‖ ≤ M := fun _ => norm_zero.trans_le hM
  have h₀ (t : Θ) : ‖(P a t,P D t,P c t)‖ ≤ M := by
    have ha := norm_cirLightPriceCoefficientPath_apply hν hr j a t
    have hD := norm_cirLightPriceCoefficientPath_apply hν hr j D t
    have hc := norm_cirLightPriceCoefficientPath_apply hν hr j c t
    exact (max_le_max ha.le (max_le_max hD.le hc.le)).trans (hb t)
  have h₁ (t : Θ) : ‖P L t‖ ≤ M := (norm_cirLightPriceCoefficientPath_apply hν hr j L t).trans_le (hL t)
  have h₂ (t : Θ) : ‖P q t‖ ≤ M := (norm_cirLightPriceCoefficientPath_apply hν hr j q t).trans_le (hq t)
  have hA : ‖A (boundedBochnerTimePath hT σ)‖ ≤ K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M :=
    norm_cirBochnerTranslatedSpatialForm_zero_boundedPaths_le hν hr ξ j false hT complete
      (P a) (P D) (P c) (P L) σ (P q) hM hK h₀ h₁ hσ h₂
  have hz : boundedBochnerTimePath hT σ = 0 := by
    apply Lp.ext
    filter_upwards [boundedBochnerTimePath_ae hT σ,Lp.coeFn_zero B ⊤ τ] with _ ht ht'
    exact ht.trans ht'.symm
  exact (congrArg (fun s : W => ‖A s‖) hz.symm).le.trans hA

end DufetelleMath.MathematicalFinance
