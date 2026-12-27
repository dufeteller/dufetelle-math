/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompactGammaMomentTests
import DufetelleMath.MathematicalFinance.CIRMomentTensorTestPairing
import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative

/-! Project the compact physical weak price tests to scalar gamma moments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "d" => cirEnergyDensity ν rate j heavy

/-- The factor-moment price test is the physical compact tensor test with the gamma density. -/
theorem cirPriceValueTest_gammaMoment {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : V)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hψS : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ) (hψI : tsupport ψ ⊆ Ioi 0) :
    let h := cirGamma_compactProfile_smooth ν rate ψ hψS hψC hψI
    let v := cirInteriorTensorTest φ (fun y => ψ y*gammaPDFReal ν rate y) hφ hφC h.1 h.2.1 h.2.2
    cirPriceValueTest ν₀ hr j heavy v u = (∫ x, cirClosedEnergyFactorMoment hν hr j heavy hψ 0 u x*φ x) := by
  intro h v
  have he (z : ℝ × ℝ) : S u z*(v.val z/d z) = (S u z*v.val z)/d z := (mul_div_assoc _ _ _).symm
  have hZero (z : ℝ × ℝ) (hz : z.2 ≤ 0) : S u z*v.val z = 0 := by
    have hv : v.val z = 0 := image_eq_zero_of_notMem_tsupport (fun hz' => (not_lt_of_ge hz) (v.prop.2.2 hz'))
    rw [hv,mul_zero]
  change (innerSL ℝ ((memLp_cirInteriorTest_div_density ν₀ hr j heavy v).toLp (fun z => v.val z/d z))).comp S u = _
  rw [cirPriceTest_integral μ (memLp_cirInteriorTest_div_density ν₀ hr j heavy v)]
  simp_rw [he]
  exact (cirEnergy_integral_div_density ν₀ hr j heavy (fun z => S u z*v.val z) hZero).trans
    (integral_cirClosedEnergyFactorMoment_gammaDensity hν hr j heavy hψ u hφ.continuous hφC).symm

/-- The opposite price derivative of the same tensor test has the scalar
weak moment pairing with the same factor profile. -/
theorem cirPriceWeakDerivativeTest_gammaMoment {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : V)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hψS : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ) (hψI : tsupport ψ ⊆ Ioi 0) :
    let h := cirGamma_compactProfile_smooth ν rate ψ hψS hψC hψI
    let v := cirInteriorTensorTest φ (fun y => ψ y*gammaPDFReal ν rate y) hφ hφC h.1 h.2.1 h.2.2
    cirPriceWeakDerivativeTest ν₀ hr j heavy v u = -(∫ x, cirClosedEnergyFactorMoment hν hr j heavy hψ 0 u x*deriv φ x) := by
  intro h v
  let f (z : ℝ × ℝ) := -((deriv φ z.1)*(ψ z.2*gammaPDFReal ν rate z.2))
  have hD (z : ℝ × ℝ) : -fderiv ℝ v.val z (1,0) = f z :=
    congrArg Neg.neg ((cirInteriorTensorTest_derivatives hφ hφC h.1 h.2.1 h.2.2 z).1)
  have hZero (z : ℝ × ℝ) (hz : z.2 ≤ 0) : S u z * f z = 0 := by
    have hz' : ψ z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun he => (not_lt_of_ge hz) (hψI he))
    simp [f,hz']
  change (innerSL ℝ ((memLp_cirInteriorTest_neg_priceDerivative_div_density ν₀ hr j heavy v).toLp
    (fun z => (-fderiv ℝ v.val z (1,0))/d z))).comp S u = _
  rw [cirPriceTest_integral μ (memLp_cirInteriorTest_neg_priceDerivative_div_density ν₀ hr j heavy v)]
  calc
    _ = ∫ z, (S u z*f z)/d z ∂μ := by simp_rw [hD,← mul_div_assoc]
    _ = ∫ z, S u z*f z := cirEnergy_integral_div_density ν₀ hr j heavy (fun z => S u z*f z) hZero
    _ = -(∫ z, S u z*(deriv φ z.1*(ψ z.2*gammaPDFReal ν rate z.2))) := by
      rw [← integral_neg]
      simp only [f,mul_neg]
    _ = _ := congrArg Neg.neg
      (integral_cirClosedEnergyFactorMoment_gammaDensity hν hr j heavy hψ u
        (hφ.continuous_deriv (by norm_num)) hφC.deriv).symm

end DufetelleMath.MathematicalFinance
