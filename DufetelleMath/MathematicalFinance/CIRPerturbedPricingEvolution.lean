/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedFormStepsGenerator
import DufetelleMath.MathematicalFinance.CIRFormEvolution
import DufetelleMath.MathematicalFinance.CIRSmallBandCorrection

/-! Positive signed evolution of the perturbed forms and the physical generator. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T s t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Op" => (H →L[ℝ] H)
local notation "cl" => clampTimeInterval hT.le

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {n : ℕ}
local notation "Dir" => (cirJointVarianceDirections T n : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)

/-- Positivity, composition, signed mass and the full generator for every
subinterval. The time evaluation retains the original perturbations. -/
def IsCIRPerturbedPricingEvolution (a ξ : ℝ) (Q c : Path) (w p : Θ × ℝ → ℝ)
    (e : Param) (Z : ℝ → ℝ → Op) : Prop :=
  (∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ Z s t v z) ∧
  (∀ s, Z s s = ContinuousLinearMap.id ℝ H) ∧
  (∀ s t u, s ≤ t → t ≤ u → (Z t u).comp (Z s t) = Z s u) ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ v : H,
    ContinuousOn (fun u => Z s (s+u) v) (Icc 0 (t-s)) ∧
    (∫ z, Z s t v z ∂cirPriceGammaLaw ν rate (Q t)) =
      (∫ z, v z ∂cirPriceGammaLaw ν rate (Q s)) ∧
    ∀ φ : ℝ × ℝ → ℝ, IsCIRGeneratorTest φ →
      let b := fun u => ∫ z, Z s (s+u) v z *
        cirPerturbedSpatialGenerator ν rate a ξ c w p e (cl (s+u)) φ z
          ∂cirPriceGammaLaw ν rate (Q (s+u))
      IntegrableOn b (Ioc 0 (t-s)) ∧
        (∫ z, Z s t v z * φ z ∂cirPriceGammaLaw ν rate (Q t)) -
        (∫ z, v z * φ z ∂cirPriceGammaLaw ν rate (Q s)) = ∫ u in Ioc 0 (t-s), b u

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a ξ : ℝ} {Q c f g : ℝ → ℝ → ℝ} {w p : Icc (0 : ℝ) T × ℝ → ℝ}
    {e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n}
    {y : D}

local notation "Uni" => HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) 0
local notation "Step" => IsCIRFormStep ν rate 0

/-- All schedules share this one positive evolution, which is uniquely
determined as an interval operator by the physical time forms. -/
theorem HasCIRUniqueFormAdjoint.perturbedEvolution {F : D → Θ → Y → Prop}
    (h : Uni F y) (hp : IsCIRBandReference ν rate T Q f)
    (hh : IsCIRPerturbedFormProfile hν hr hT a ξ c w p e f g (fun t => F y (cl t))) :
    ∃ Z : ℝ → ℝ → Op,
      (∀ s t, s ≤ t → Step (fun u => F y (cl u)) s t (Z s t)) ∧
      (∀ s t A, Step (fun u => F y (cl u)) s t A → A = Z s t) ∧
      IsCIRPerturbedPricingEvolution (ν := ν) (rate := rate) hT a ξ Q c w p e Z := by
  have he := HasCIRFormAdjoint.evolution 0 h.1 h.2 (θ := cl) (clampTimeInterval hT.le).measurable
  refine he.elim fun Z hz => ⟨Z,hz.1,hz.2.2.2.2,hz.2.1,hz.2.2.1,hz.2.2.2.1,?_⟩
  intro s t hs hst ht v
  have hi (b : ℝ) (hb : s ≤ b) (_ : b ≤ t) := hz.1 s b hb
  have hu (x : ℝ) := h.2 (cl x)
  refine ⟨continuousOn_cirFormSteps ν rate hu hi hst v,?_,?_⟩
  · exact IsCIRFormStep.perturbedMass hν hr hT (hz.1 s t hst) hs ht hh hp v
  · exact fun φ hφ => cirPerturbedFormSteps_generator hν hr hT hu hi hs hst ht hh hp v φ hφ

end DufetelleMath.MathematicalFinance
