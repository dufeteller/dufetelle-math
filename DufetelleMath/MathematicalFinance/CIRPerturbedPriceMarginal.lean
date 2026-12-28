/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPriceTest
import DufetelleMath.MathematicalFinance.CIRMarkedPhysicalSlice

/-! Projecting the perturbed variance under the physical log-price marginal. -/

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

/-- The factor, correlation and joint variance perturbations disappear
from the weak equation for the marginal through the marked projection. -/
theorem IsCIRPerturbedForwardEquation.marginal
    {ν rate a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : U → ℝ} {e : Param} {ρ : Θ → Measure Z}
    (he : IsCIRPerturbedForwardEquation hT ν rate a ξ c w p e ρ)
    (hc : HasCIRPerturbedCoefficients ν rate a ξ c w p (cirFactorDirectionB e.1)
      (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) ρ)
    (q : ℝ → ℝ → ℝ) (h m : U → ℝ) (hh : ∀ t, Continuous (fun x => h (t,x)))
    (hcal : ∀ t : Θ, IsCIRMarkedPhysicalSlice ν rate a (q t.val) h m w (V e.2.1) t (ρ t)) :
    IsCIRPriceForwardEquation hT a h (fun t => (ρ t).map Prod.fst) := by
  intro φ hφ cφ b
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hD : Continuous (cirLogPriceTest φ) :=
    ((hd.continuous_deriv (by simp)).sub hd.continuous).div_const 2
  have cD : HasCompactSupport (cirLogPriceTest φ) := by
    unfold cirLogPriceTest
    simp only [div_eq_mul_inv]
    exact (cφ.deriv.deriv.sub cφ.deriv).mul_right
  obtain ⟨B,hB⟩ := cD.exists_bound_of_continuous hD
  have h₀ := IsCIRPerturbedForwardEquation.price hT he hc φ hφ cφ
  have eq (s : ℝ) :
      (∫ z, cirLogPriceTest φ z.1 * cirMarkedPriceVariance ν rate a w (V e.2.1) cl[s] z ∂ρ cl[s]) = b s := by
    refine ((hcal cl[s]).2 (cirLogPriceTest φ) B hD.measurable hB).trans ?_
    have hm := hD.mul ((continuous_const (y := a)).mul ((continuous_const (y := (1 : ℝ))).add (hh cl[s])))
    exact (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm
  have eq' (t : Θ) : (∫ x, φ x ∂(ρ t).map Prod.fst) = ∫ z, φ z.1 ∂ρ t :=
    integral_map measurable_fst.aemeasurable hφ.continuous.aestronglyMeasurable
  refine ⟨h₀.1.congr (Eventually.of_forall eq),?_⟩
  intro t
  exact (congrArg₂ (· - ·) (eq' t) (eq' ⟨0,le_rfl,hT.le⟩)).trans
    ((h₀.2 t).trans (integral_congr_ae (Eventually.of_forall eq)))

end DufetelleMath.MathematicalFinance
