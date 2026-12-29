/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarSquareRoot

/-! Pass from regularity of the five scalar functions to that of every coefficient of the physical equation. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {a₀ a₁ r B ν rate ξ : ℝ}

theorem HasCIRPriceDerivatives.div_const {f : ι → Θ → ℝ → ℝ}
    (hf : HasCIRPriceDerivatives n f) (c : ℝ) :
    HasCIRPriceDerivatives n (fun i t x => f i t x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

theorem cirMovingCoefficientJets_of_scalar
    (s : Θ → CIRMovingSurfaceAt a₀ a₁ r) (d : ι → Θ → CIRMovingDriftAt B) (hpos : 0 < a₀)
    (ha : HasCIRPriceDerivatives n (fun (_ : ι) t x => (s t).a x))
    (hρ : HasCIRPriceDerivatives n (fun (_ : ι) t x => (s t).ρ x))
    (hD : HasCIRPriceDerivatives n (fun i t x => (d i t).D x))
    (hc : HasCIRPriceDerivatives n (fun i t x => (d i t).c x))
    (hw : HasCIRPriceDerivatives n (fun i t => (d i t).score)) :
    HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n :=
  ⟨ha.div_const 2,(hρ.mul (ha.sqrt hpos fun _ t x => ((s t).bounds x).1)).mul_const ξ,
    hc.const_mul ν,(hD.const_mul (rate/ν)).sub (hc.const_mul rate),hc.const_mul (ν/2),
    hD.sub (hc.const_mul (ν/2)),hw⟩

end DufetelleMath.MathematicalFinance
