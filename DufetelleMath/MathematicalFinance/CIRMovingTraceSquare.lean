/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalSquareDensity
import DufetelleMath.MathematicalFinance.CIRSpaceTimeLaw
import DufetelleMath.MathematicalFinance.CIRRegularReference

/-! A continuous relative trace in the central light pivot induces a single space-time law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "Θ" => Icc (0:ℝ) T
local notation "μ₀" => cirEnergyMeasure ν rate ((0:ℤ):ℝ) false
local notation "H" => (Lp ℝ 2 μ₀ : Type)
local notation "Law[" p "," u "]" => fun t : Θ => (cirPriceGammaLaw ν rate (p t.val)).withDensity
  (fun z => ENNReal.ofReal (1 + u t z))

include hν hr in
/-- A nonnegative relative density, continuous in the light pivot,
gives the space-time kernel and every polynomial factor moment. -/
theorem cirMovingTrace_spaceTime (p : ℝ → ℝ → ℝ) (hp : IsCIRRegularReference ν rate T p)
    (u : C(Θ,H)) (hu : ∀ t, ∀ᵐ z ∂μ₀, 0 ≤ 1 + u t z)
    (hm : ∀ t, IsProbabilityMeasure ((Law[p,u]) t)) : HasCIRSpaceTimeLaw (Law[p,u]) := by
  refine hasCIRSpaceTimeLaw_of_squareDensity hν hr ?_ hm
  let _ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr ((0:ℤ):ℝ) false
  let D (t : Θ) (z : ℝ × ℝ) := p t.val z.1 / cirPriceBandWeight 0 z.1
  have hd (t : Θ) : cirPriceGammaLaw ν rate (p t.val) =
      (μ₀).withDensity (ENNReal.ofReal ∘ D t) := by
    refine (cirLightEnergyMeasure_withDensity_price hν hr ((0:ℤ):ℝ)
      (p t.val) (hp.1 t).1).trans (withDensity_congr_ae ?_)
    exact ae_of_all _ fun z => by simp only [Function.comp_apply,D,Int.cast_zero]
  have he : (Law[p,u]) = fun t : Θ => ((μ₀).withDensity (ENNReal.ofReal ∘ D t)).withDensity
      (fun z => ENNReal.ofReal (1 + u t z)) :=
    funext fun t => congrArg (fun m : Measure (ℝ × ℝ) =>
      m.withDensity (fun z => ENNReal.ofReal (1 + u t z))) (hd t)
  rw [he]
  obtain ⟨B,hB,hb⟩ := hp.2.2.2
  exact hasContinuousSquareDensity_of_relative D (fun t => (hp.2.1 t).comp continuous_fst)
    (fun z => hp.2.2.1 z.1) hB (fun t z => hb t z.1)
    (fun t z => div_nonneg ((hp.1 t).2.1 z.1) (cirPriceBandWeight_pos 0 z.1).le) u hu

end DufetelleMath.MathematicalFinance
