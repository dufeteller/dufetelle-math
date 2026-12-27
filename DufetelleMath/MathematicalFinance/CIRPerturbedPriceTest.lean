/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedJetBound
import DufetelleMath.MathematicalFinance.CIRPerturbedTimeBound
import DufetelleMath.MathematicalFinance.CIRForwardDominated
import DufetelleMath.MathematicalFinance.CIRPriceForwardEquation

/-! Removing the factor cutoff with the perturbed generator envelope. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × D × D)
local notation "V" => cirJointVarianceValue
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial

open DufetelleMath.Analysis

variable (hT : 0 < T)

local notation "cl[" t "]" => clampTimeInterval hT.le t
local notation "τ" => volume.restrict (Ioc 0 T)

/-- Only the integrable coefficients and probability mass are used in
the cutoff limit. In particular no boundary value of a derivative of a
factor perturbation is needed. -/
theorem IsCIRPerturbedForwardEquation.price
    {ν rate a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : U → ℝ} {e : Param} {ρ : Θ → Measure Z}
    (he : IsCIRPerturbedForwardEquation hT ν rate a ξ c w p e ρ)
    (hc : HasCIRPerturbedCoefficients ν rate a ξ c w p (cirFactorDirectionB e.1)
      (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) ρ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
    let b := fun u => ∫ z, cirLogPriceTest φ z.1 *
      cirMarkedPriceVariance ν rate a w (V e.2.1) cl[u] z ∂ρ cl[u]
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      (∫ z, φ z.1 ∂ρ t) - (∫ z, φ z.1 ∂ρ ⟨0,le_rfl,hT.le⟩) = ∫ u in Ioc 0 t.val, b u := by
  intro b
  obtain ⟨v,K,hK,hv,hb,hl⟩ := exists_cirPriceTestCutoff φ hφ cφ
  let G (n : ℕ) (u : ℝ) := cirPerturbedSpatialGenerator ν rate a ξ c w p e cl[u] (v n)
  let d (n : ℕ) (u : ℝ) := ∫ z, G n u z ∂ρ cl[u]
  let B := cirPerturbedGeneratorEnvelope ν rate a ξ c w p e
  let L (u : ℝ) := (∫ z, B cl[u] z ∂ρ cl[u]) * K
  have ht := HasCIRPerturbedCoefficients.timeBound hT (e := e) hc
  have hi : IntegrableOn L (Ioc 0 T) := ht.2.mul_const K
  have hd : ∀ u, (∀ n, ‖d n u‖ ≤ L u) ∧ Tendsto (fun n => d n u) atTop (𝓝 (b u)) := by
    intro u
    have H := (ht.1 cl[u]).mul_const K
    have hbound (n : ℕ) : ∀ᵐ z ∂ρ cl[u], ‖G n u z‖ ≤ B cl[u] z * K := by
      refine Eventually.of_forall fun z => ?_
      obtain ⟨_,hp,hpp,hpy,hy,hyy⟩ := hb n z
      unfold G cirPerturbedSpatialGenerator B cirPerturbedGeneratorEnvelope cirGeneratorEnvelope
      exact cirPerturbedJet_bound _ _ _ _ hp hpp hpy hy hyy
    constructor
    · intro n
      unfold L
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le H (hbound n)
    · refine tendsto_integral_of_dominated_convergence (F := fun n => G n u)
        (f := fun z => cirLogPriceTest φ z.1 * cirMarkedPriceVariance ν rate a w (V e.2.1) cl[u] z)
        _ (fun n => HasCIRPerturbedCoefficients.generator_measurable (e := e) hc cl[u] (hv n))
          H hbound (Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq ?_)
      refine (hl z).mono fun n hn => ?_
      obtain ⟨_,hp,hpp,hpy,hy,hyy⟩ := hn
      unfold G cirPerturbedSpatialGenerator cirLogPriceTest
      rw [hp,hpp,hpy,hy,hyy]
      ring
  refine cirForwardEquation_dominated hT (fun n t => ∫ z, v n z ∂ρ t) d
    (fun t => ∫ z, φ z.1 ∂ρ t) b L hi (fun n => he (v n) (hv n)) ?_
    (Eventually.of_forall fun u => (hd u).1) (Eventually.of_forall fun u => (hd u).2)
  intro t
  obtain ⟨κ,hκ,hρ,_⟩ := hc.2
  have hp : IsProbabilityMeasure (ρ t) := hρ t ▸
    (inferInstance : IsProbabilityMeasure (κ t : Measure Z))
  exact tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (hv n).1.continuous.aestronglyMeasurable) (integrable_const K)
    (fun n => Eventually.of_forall fun z => (hb n z).1)
    (Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq ((hl z).mono fun _ hn => hn.1))

end DufetelleMath.MathematicalFinance
