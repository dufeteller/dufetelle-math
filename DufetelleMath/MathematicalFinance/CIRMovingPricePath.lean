/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTimeWindow
import Foundations.MeasureTheory.ContinuousL2Multiplier

/-! Continuity on each spatial vector for the bounded price multipliers.
No uniform-in-price time modulus for the correlation is used. -/

open MeasureTheory TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

variable {ι : Type*} [TopologicalSpace ι] {ν rate a₀ a₁ r B : ℝ}

/-- The score compares the fixed entrance profile and a fixed localization
weight. The other coefficients may vary with time at each price. -/
structure HasCIRMovingPricePath (s : ι → CIRMovingSurfaceAt a₀ a₁ r)
    (d : ι → CIRMovingDriftAt B) : Prop where
  variance : ∀ x, Continuous (fun t => (s t).a x)
  correlation : ∀ x, Continuous (fun t => (s t).ρ x)
  drift : ∀ x, Continuous (fun t => (d t).D x)
  transport : ∀ x, Continuous (fun t => (d t).c x)
  score : ∀ t t', (d t).score = (d t').score

variable [FirstCountableTopology ι] (μ : Measure (ℝ × ℝ))
local notation "H" => (Lp ℝ 2 μ : Type)

theorem continuous_cirMovingPriceMap_apply (b : ι → ℝ → ℝ)
    (hm : ∀ t, Measurable (b t)) (hb : ∀ t x, |b t x| ≤ B)
    (hc : ∀ x, Continuous (fun t => b t x)) {v : ι → H} (hv : Continuous v) :
    Continuous (fun t => cirMovingPriceMap μ (hm t) (hb t) (v t)) := by
  exact continuous_boundedRealLpMultiplier_apply (μ := μ)
    (b := fun t (z : ℝ × ℝ) => b t z.1) (C := B) (fun t => (hm t).comp measurable_fst)
    (fun t z => by rw [Real.norm_eq_abs]; exact hb t z.1) (fun z => hc z.1) hv

variable {s : ι → CIRMovingSurfaceAt a₀ a₁ r} {d : ι → CIRMovingDriftAt B}

theorem continuous_cirMovingHalfMap_apply (h : HasCIRMovingPricePath s d)
    {v : ι → H} (hv : Continuous v) :
    Continuous (fun t => (s t).halfMap μ (v t)) := by
  exact continuous_boundedRealLpMultiplier_apply_ae (μ := μ)
    (b := fun t (z : ℝ × ℝ) => (s t).a z.1/2) (C := a₁/2) (fun t => (s t).measurable_half)
    (fun t => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (s t).half_bound z.1)
    (ae_of_all _ fun z => (h.variance z.1).div_const 2) hv

theorem continuous_cirMovingCrossMap_apply (h : HasCIRMovingPricePath s d) (ξ : ℝ)
    {v : ι → H} (hv : Continuous v) :
    Continuous (fun t => (s t).crossMap μ ξ (v t)) := by
  exact continuous_boundedRealLpMultiplier_apply_ae (μ := μ)
    (b := fun t (z : ℝ × ℝ) => (s t).ρ z.1 * Real.sqrt ((s t).a z.1) * ξ)
    (C := Real.sqrt a₁ * |ξ|) (fun t => (s t).measurable_cross ξ)
    (fun t => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact (s t).cross_bound ξ z.1)
    (ae_of_all _ fun z => ((h.correlation z.1).mul (h.variance z.1).sqrt).mul continuous_const) hv

end DufetelleMath.MathematicalFinance
