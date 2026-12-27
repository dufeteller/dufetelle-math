/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianHeat
import DufetelleMath.MathematicalFinance.CIRStationaryPriceConvolutionSmooth
import DufetelleMath.MathematicalFinance.CIRCompensatedPriceCorrelationBound

/-! Physical scalar current on the compensated Gaussian reference. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical marginal for constant variance rate `a`. -/
noncomputable def cirGaussianCompensatedPriceDensityAt (a b t : ℝ) : ℝ → ℝ :=
  cirGaussianCompensatedPriceDensity b (a*t).toNNReal

/-- The unnormalized scalar current is the one in the forward marginal equation. -/
noncomputable def cirGaussianCompensatedPriceCurrent (a b t x : ℝ) : ℝ :=
  (a/2)*(cirGaussianCompensatedPriceDensityAt a b t x+deriv (cirGaussianCompensatedPriceDensityAt a b t) x)

/-- The compensated price current is the normalized coefficient times the marginal. -/
theorem cirGaussianCompensatedPriceCurrent_eq {b : ℝ} (hb : 1 ≤ b) (a t x : ℝ) :
    let v := (a*t).toNNReal
    cirGaussianCompensatedPriceCurrent a b t x = cirGaussianCompensatedPriceDensityAt a b t x *
      cirConvolvedStationaryPriceDrift a b (gaussianReal ((v : ℝ)/2) v) x := by
  intro v
  have hq : 0 < cirGaussianCompensatedPriceDensityAt a b t x :=
    (cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal ((v : ℝ)/2) v)).1 x
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  change (a/2)*(Q x+deriv Q x) = Q x*((a/2)*(1+deriv Q x/Q x))
  have hQ : Q x ≠ 0 := hq.ne'
  field_simp [hQ]

/-- The positive-date price current and the marginal have the same evolution derivative. -/
theorem hasDerivAt_cirGaussianCompensatedPriceDensityAt_current {a b t : ℝ} (ha : 0 < a)
    (hb : 1 ≤ b) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (cirGaussianCompensatedPriceCurrent a b t)
      (deriv (cirGaussianCompensatedPriceCurrent a b t) x) x ∧
    HasDerivAt (fun s => cirGaussianCompensatedPriceDensityAt a b s x)
      (deriv (cirGaussianCompensatedPriceCurrent a b t) x) t := by
  let v := (a*t).toNNReal
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  let P := gaussianReal ((v : ℝ)/2) v
  have hP (k : ℕ) : HasDerivAt (iteratedDeriv k Q) (iteratedDeriv (k+1) Q x) x :=
    hasDerivAt_cirConvolvedStationaryPriceDensity_priceJet hb P k x
  have hx₀ : HasDerivAt Q (deriv Q x) x := by simpa only [iteratedDeriv_zero,zero_add,iteratedDeriv_one] using hP 0
  have hx₁ : HasDerivAt (deriv Q) (iteratedDeriv 2 Q x) x := by simpa only [iteratedDeriv_one] using hP 1
  have hF : HasDerivAt (cirGaussianCompensatedPriceCurrent a b t)
      ((a/2)*(deriv Q x+iteratedDeriv 2 Q x)) x := (hx₀.add hx₁).const_mul (a/2)
  have hT := hasDerivAt_cirGaussianCompensatedPriceDensity_varianceJet hb (mul_pos ha ht) 0 x
  simp only [iteratedDeriv_zero,zero_add,iteratedDeriv_one] at hT
  have hA : HasDerivAt (fun s => a*s) a t := by simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul a
  have hh := hT.comp t hA
  have hTime : HasDerivAt (fun s => cirGaussianCompensatedPriceDensityAt a b s x)
      ((a/2)*(deriv Q x+iteratedDeriv 2 Q x)) t := by
    change HasDerivAt (fun s => cirGaussianCompensatedPriceDensityAt a b s x)
      (((deriv Q x+iteratedDeriv 2 Q x)/2)*a) t at hh
    convert hh using 1
    ring
  rw [hF.deriv]
  exact ⟨hF,hTime⟩

/-- The time logarithmic derivative is uniformly bounded in both price and positive time. -/
theorem exists_cirGaussianCompensatedPriceDensityAt_timeScore_bound {b : ℝ} (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a t : ℝ}, 0 < a → 0 < t → ∀ x,
      |deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t /
        cirGaussianCompensatedPriceDensityAt a b t x| ≤ a*C := by
  obtain ⟨C,hC,h⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb 2
  refine ⟨C,hC,?_⟩
  intro a t ha ht x
  let v := (a*t).toNNReal
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  let P := gaussianReal ((v : ℝ)/2) v
  have hOneJet : ‖iteratedDeriv 1 Q x‖ ≤ C*Q x := ((h P).2 1 (by omega) x).2
  have hOne : ‖deriv Q x‖ ≤ C*Q x := by simpa only [iteratedDeriv_one] using hOneJet
  have hTwo : ‖iteratedDeriv 2 Q x‖ ≤ C*Q x := ((h P).2 2 le_rfl x).2
  have hPos : 0 < Q x := (h P).1 x
  have hT := (hasDerivAt_cirGaussianCompensatedPriceDensity_varianceJet hb (mul_pos ha ht) 0 x).comp t
    (show HasDerivAt (fun s => a*s) a t by simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul a)
  have hEq : deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t =
      (a/2)*(deriv Q x+iteratedDeriv 2 Q x) := by
    have hE := hT.deriv
    simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at hE
    change deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t =
      (deriv Q x+iteratedDeriv 2 Q x)/2*a at hE
    exact hE.trans (by ring)
  change |deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t/Q x| ≤ _
  rw [hEq,abs_div,abs_of_pos hPos,div_le_iff₀ hPos,abs_mul,abs_of_pos (by positivity : 0 < a/2)]
  calc
    _ ≤ (a/2)*(‖deriv Q x‖+‖iteratedDeriv 2 Q x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (a/2)*(C*Q x+C*Q x) := mul_le_mul_of_nonneg_left (add_le_add hOne hTwo) (by positivity)
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
