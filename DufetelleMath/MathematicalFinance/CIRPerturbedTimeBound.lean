/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedSpaceTimeCoefficients
import DufetelleMath.MathematicalFinance.CIRPerturbedSpatialGenerator
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! An integrable time bound for the full coefficients of the perturbed generator. -/

open MeasureTheory Set ProbabilityTheory
open scoped ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × D × D)
local notation "V" => cirJointVarianceValue

/-- Sum of the absolute values of the two variances, the covariance and the factor drift. -/
noncomputable def cirGeneratorEnvelope (v c b y : ℝ) : ℝ := |v| + |c| + |b| + |y|

/-- Coefficients in generator order, before dividing either variance by two. -/
noncomputable def cirPerturbedGeneratorEnvelope (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ)
    (w p : U → ℝ) (e : Param) (t : Θ) (z : Z) :=
  cirGeneratorEnvelope
    (cirMarkedPriceVariance ν rate a w (V e.2.1) t z)
    (cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) p
      (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) t z)
    (cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1) t z.2)
    (cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1) t z.2)

private theorem integrable_envelope {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν rate a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : U → ℝ} (e : Param)
    {tx : Ω → Θ × Z}
    (h : HasIntegrableCIRPerturbedCoefficients ν rate a ξ c w p
      (cirFactorDirectionB e.1) (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) tx μ) :
    Integrable (fun i => cirPerturbedGeneratorEnvelope ν rate a ξ c w p e (tx i).1 (tx i).2) μ := by
  obtain ⟨_,hb,hv,hc,hy⟩ := h
  exact ((hv.abs.add hc.abs).add hb.abs).add hy.abs

/-- The clamped Lebesgue time measure is a finite time weight. Integrating the
space-time envelope against the conditional law gives the required time bound. -/
theorem HasCIRPerturbedCoefficients.timeBound (hT : 0 < T)
    {ν rate a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : U → ℝ} {e : Param} {ρ : Θ → Measure Z}
    (hc : HasCIRPerturbedCoefficients ν rate a ξ c w p (cirFactorDirectionB e.1)
      (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) ρ) :
    (∀ t, Integrable (cirPerturbedGeneratorEnvelope ν rate a ξ c w p e t) (ρ t)) ∧
    IntegrableOn (fun r => ∫ z,
      cirPerturbedGeneratorEnvelope ν rate a ξ c w p e (clampTimeInterval hT.le r) z
        ∂ρ (clampTimeInterval hT.le r)) (Ioc 0 T) := by
  constructor
  · intro t
    have h := integrable_envelope e (tx := fun z : Z => (t,z)) (hc.1 t)
    exact h
  obtain ⟨K,hK,hρ,hσ⟩ := hc.2
  let σ : Measure Θ := (volume.restrict (Ioc 0 T)).map (clampTimeInterval hT.le)
  have hi := integrable_envelope e (tx := id) (hσ σ)
  unfold Measure.compProd at hi
  have ht : Integrable (fun t => ∫ z, cirPerturbedGeneratorEnvelope ν rate a ξ c w p e t z
      ∂K t) σ := hi.integral_compProd
  rw [← funext hρ]
  exact ht.comp_measurable (clampTimeInterval hT.le).continuous.measurable

end DufetelleMath.MathematicalFinance
