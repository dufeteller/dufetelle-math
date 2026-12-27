/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPositiveInput
import DufetelleMath.MathematicalFinance.CIRPerturbedGammaEntrance
import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorRates

/-! Identification of the positive-factor inputs with the original physical
coefficients on the whole half-plane, with the original product entrance. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open LSV.PositiveFactor.Scaffold LSV.Heston DufetelleMath.Analysis
attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T b ν rate ξ r δ : ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => cirJointVarianceValue

/-- Exact profile P1 through P4 for every direction of the indicated
order satisfying the variance restriction and the two derivative bounds.
The profile parameters and entrance are common to the entire ball. -/
def HasCIRPerturbedPositiveProfile (n : ℕ) (b ν rate ξ r δ : ℝ) (ρ : Θ → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ (P : PositiveParameters) (μ : ProbabilityMeasure (ℝ × ℝ)),
    1 < P.nu ∧ P.nu ≤ ν ∧ P.rhoStar = r+δ ∧ P.sPlus = ξ*(1+δ) ∧
    P.A = ξ^2*rate/2*(ν/rate)-δ ∧
    (μ : Measure (ℝ × ℝ)) = cirStationaryInitialTraceLaw b ν rate ∧
    PositiveInitialData P μ ∧ ∀ (e : cirFactorDirections T × cirJointVarianceDirections T n ×
      cirJointVarianceDirections T n), ‖e‖ ≤ δ → IsCIRPositiveDirection M e →
    ∀ A : LocalVariance, ∃ d : PositiveInput A P, ∀ (t : Θ) (x y : ℝ), 0 < y →
      d.mu (t.val,y) = cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1) t y ∧
      d.s (t.val,y) = ξ*(1+cirFactorDirectionE e.1 t y) ∧
      (d.s (t.val,y) * Real.sqrt y)^2 = cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1) t y ∧
      d.v (t.val,y) = y*(1+V e.2.1 t (x,y)) ∧ d.rho (t.val,(x,y)) = ρ t x + V e.2.2 t (x,y) ∧
      d.c0 t.val = 0

theorem IsCIRPerturbedCoefficientBall.positiveProfile
    (h : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (hT : 0 ≤ T) (hb : 1 < b) (hν : 0 < ν) (hk : 0 < rate) (hr : 0 ≤ r)
    (n : ℕ) (ρ : Θ → ℝ → ℝ) (hρ : Measurable (fun z : Θ × ℝ => ρ z.1 z.2))
    (hρb : ∀ t x, |ρ t x| ≤ r) :
    HasCIRPerturbedPositiveProfile n b ν rate ξ r δ ρ := by
  intro M hM
  have ht := h.profileThreshold hr hM
  have hh : 2*(ξ^2*rate/2)*(ν/rate)/ξ^2 = ν := by
    have hξ := h.xi_pos
    field_simp
  refine ⟨h.positiveParameters hr hM,
    ⟨cirStationaryInitialTraceLaw b ν rate,
      (cirStationaryInitialTraceLaw_probability_and_integrableSpot hb hν hk).1⟩,
    ht.1,ht.2.trans_eq hh,rfl,rfl,rfl,rfl,h.gammaEntrance hr hM hb hν hk,?_⟩
  intro e he hv A
  refine ⟨h.positiveInput hT hr hM ρ hρ hρb e he hv A,?_⟩
  intro t x y hy
  let i := clampTimeInterval hT t.val
  have hi : i = t := (clampTimeInterval_apply_of_mem hT t.prop).trans (Subtype.eta t t.prop)
  change ξ^2*rate/2*(ν/rate-y)+(1+y)*cirFactorDirectionB e.1 i y = _ ∧
    ξ*(1+cirFactorDirectionE e.1 i y) = _ ∧
    (ξ*(1+cirFactorDirectionE e.1 i y)*Real.sqrt y)^2 = _ ∧
    y*(1+V e.2.1 i (0,y)) = _ ∧ ρ i x + V e.2.2 i (x,y) = _ ∧ (0:ℝ) = 0
  rw [hi,hv.independent t x y hy]
  refine ⟨?_,rfl,?_,rfl,rfl,rfl⟩
  · unfold cirPerturbedFactorDrift
    congr 1
    field_simp
  · rw [mul_pow,mul_pow,Real.sq_sqrt hy.le,cirPerturbedFactorVariance]
    ring

end DufetelleMath.MathematicalFinance
