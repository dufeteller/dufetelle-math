/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSliceCalibration
import DufetelleMath.MathematicalFinance.CIRMovingPriceMarginal
import DufetelleMath.MathematicalFinance.CIRMovingBandForward

/-! The joint and price equations share one calibrated measure curve. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
variable {ν rate T ξ β M N η : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => (Θ × ℝ)
local notation "Z" => (ℝ × ℝ)
local notation "μ₀" => cirEnergyMeasure ν rate ((0:ℤ):ℝ) false
local notation "γ" => gammaMeasure ν rate
local notation "π[" s "]" => clampTimeInterval hT.le s
local notation "Ref" => cirStationaryPriceDensity β

/-- The probability curve, conditional variance, price density and scalar
equation are all about a single measure, with the same observed increments. -/
def IsCIRMovingProjectedLaw (ν rate ξ β : ℝ) (a c v m w y : U → ℝ)
    (ρ : Θ → Measure Z) : Prop :=
  HasCIRSpaceTimeLaw ρ ∧
  IsCIRMovingProbabilityForward hT ν rate ξ β
    (fun t x => a (π[t],x) * (1+w (π[t],x))) (fun t x => c (π[t],x) * (1+y (π[t],x))) ρ ∧
  (∀ t, IsCIRCalibratedPhysicalSlice ν rate 1 (cirStationaryPriceDensity β)
    (fun z => a z + v z - 1) m (fun z => a z * (1+w z) - 1) t (ρ t)) ∧
  IsCIRMovingPriceEquation hT a v (fun t => (ρ t).map Prod.fst)

include hν hr in
theorem cirMovingProjectedLaw_of_moments (hb : 1 ≤ β)
    (a c v m k w y : U → ℝ) (u : Θ → Lp ℝ 2 μ₀) (ρ : Θ → Measure Z)
    (hρ : HasCIRSpaceTimeLaw ρ)
    (hf : IsCIRMovingProbabilityForward hT ν rate ξ β
      (fun t x => a (π[t],x) * (1+w (π[t],x))) (fun t x => c (π[t],x) * (1+y (π[t],x))) ρ)
    (hl : ∀ t, ρ t = (cirPriceGammaLaw ν rate Ref).withDensity
      (fun z => ENNReal.ofReal (1 + u t z)))
    (hu : ∀ t, ∀ᵐ z ∂μ₀, 0 ≤ 1 + u t z)
    (hm : ∀ t, ∀ᵐ x : ℝ, m (t,x) = ∫ y, (1 : ℝ) * u t (x,y) ∂γ)
    (hk : ∀ t, ∀ᵐ x : ℝ, k (t,x) = ∫ y, (rate*y/ν) * u t (x,y) ∂γ)
    (he : IsCIRRelativeCalibration (fun z => v z / a z) m k w y)
    (ha : ∀ t, Continuous (fun x => a (t,x))) (hc : ∀ t, Continuous (fun x => c (t,x)))
    (hv : ∀ t, Continuous (fun x => v (t,x))) (hw : Continuous w) (hy : Continuous y)
    (hp : ∀ t x, 0 < a (t,x))
    (hbound : ∀ t x, |a (t,x)| ≤ M ∧ |c (t,x)| ≤ N ∧ |w (t,x)| ≤ η ∧ |y (t,x)| ≤ η) :
    IsCIRMovingProjectedLaw hT ν rate ξ β a c v m w y ρ := by
  have hcal := fun t => cirMovingSlice_calibrated hν hr hb hρ t (u t) (hf.2.2 t)
    (hl t) (hu t) a v m k w y (hm t) (hk t) he (ha t).measurable (hp t)
    (fun x => (hbound t x).1) (hv t).measurable hw.measurable hy.measurable
  exact ⟨hρ,hf,hcal,cirMovingPrice_marginal hT a c v m w y ρ hρ hf.1 ha hc hv
    (fun _ => hw.comp (continuous_const.prodMk continuous_id))
    (fun _ => hy.comp (continuous_const.prodMk continuous_id)) hbound hcal⟩

end DufetelleMath.MathematicalFinance
