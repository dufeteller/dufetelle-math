/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPriceScale
import DufetelleMath.MathematicalFinance.CIRSpaceTimeCoefficients
import DufetelleMath.MathematicalFinance.CIRProbabilityReference
import DufetelleMath.MathematicalFinance.CIRMassPriceProfiles
import DufetelleMath.MathematicalFinance.CIRMassProbability

/-! Physical calibration of an untilted stationary slice in additive price coordinates. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => (Θ × ℝ)
local notation "Z" => (ℝ × ℝ)
local notation "μ₀" => cirEnergyMeasure ν rate ((0:ℤ):ℝ) false
local notation "γ" => gammaMeasure ν rate

include hν hr

/-- The central localization controls the untilted perturbation against the
stationary law even before using the forward equation. -/
theorem cirMovingSlice_integrable {β : ℝ} (hb : 1 ≤ β) (u : Lp ℝ 2 μ₀) :
    Integrable (fun z => u z) (cirPriceGammaLaw ν rate (cirStationaryPriceDensity β)) := by
  let _ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr ((0:ℤ):ℝ) false
  have hp := isCIRProbabilityReference_stationary hν hr hb
  have hb' := exists_cirStationaryMassPriceProfile_bound hb
  have hLp : MemLp (fun z : Z => cirStationaryMassPriceProfile β z.1) 2 μ₀ :=
    MemLp.of_bound ((contDiff_cirStationaryMassPriceProfile β).continuous.comp
      continuous_fst).aestronglyMeasurable hb'.choose
      (ae_of_all _ fun z => (hb'.choose_spec.2 z.1).1)
  refine (cirLightEnergyMeasure_integral_reference hν hr ((0:ℤ):ℝ)
    (cirStationaryPriceDensity β) hp.1 hp.2.1 (hLp.toLp _) u ?_).1
  filter_upwards [hLp.coeFn_toLp] with z hz
  exact hz.trans (by simp only [cirStationaryMassPriceProfile,Int.cast_zero])

/-- Calibration is a physical identity against every bounded measurable
price test, for the same probability law and the additive market. -/
theorem cirMovingSlice_calibrated {β M : ℝ} (hb : 1 ≤ β) {ρ : Θ → Measure Z}
    (hρ : HasCIRSpaceTimeLaw ρ) (t : Θ) (u : Lp ℝ 2 μ₀)
    (hp : IsProbabilityMeasure (ρ t))
    (hh : ρ t = (cirPriceGammaLaw ν rate (cirStationaryPriceDensity β)).withDensity
      (fun z => ENNReal.ofReal (1 + u z)))
    (hu : ∀ᵐ z ∂μ₀, 0 ≤ 1 + u z) (a v m k w y : U → ℝ)
    (hm : ∀ᵐ x : ℝ, m (t,x) = ∫ y, (1 : ℝ) * u (x,y) ∂γ)
    (hk : ∀ᵐ x : ℝ, k (t,x) = ∫ y, (rate*y/ν) * u (x,y) ∂γ)
    (he : IsCIRRelativeCalibration (fun z => v z / a z) m k w y)
    (ha : Measurable (fun x => a (t,x))) (hpos : ∀ x, 0 < a (t,x))
    (hM : ∀ x, |a (t,x)| ≤ M) (hv : Measurable (fun x => v (t,x)))
    (hw : Measurable w) (hy : Measurable y) :
    IsCIRCalibratedPhysicalSlice ν rate 1 (cirStationaryPriceDensity β)
      (fun z => a z + v z - 1) m (fun z => a z * (1+w z) - 1) t (ρ t) := by
  have hi := HasCIRSpaceTimeLaw.coefficients ν rate 1 1 (fun _ _ => 0) hρ
    ⟨measurable_const,0,le_rfl,fun _ _ => by simp⟩ he hw hy
  have hs := isCIRCalibratedPhysicalSlice_of_moments hν hr ((0:ℤ):ℝ) 1
    (cirStationaryPriceDensity β) (isCIRProbabilityReference_stationary hν hr hb) t
    (fun z => v z / a z) m k w y he (hv.div ha) u hu
    (cirMovingSlice_integrable hν hr hb u) hm hk (ρ t) hh hp (hi.1 t).2.2.1
  exact hs.surface ha hpos hM

end DufetelleMath.MathematicalFinance
