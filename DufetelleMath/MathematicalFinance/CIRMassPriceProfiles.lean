/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianProductDominance
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalCoefficientIdentities
import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianPhysicalBounds
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceCoefficientPaths

/-! Price tests for the total mass in the central light graph. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

local notation "W" => cirPriceBandWeight 0

/-- The compensated price profile relative to the central localization weight. -/
noncomputable def cirGaussianMassPriceProfile (a b t x : ℝ) :=
  cirGaussianCompensatedPriceDensityAt a b t x / W x

/-- The stationary price profile relative to the central localization weight. -/
noncomputable def cirStationaryMassPriceProfile (b x : ℝ) :=
  cirStationaryPriceDensity b x / W x

private theorem massPriceProfile_deriv (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (x : ℝ) (hq : 0 < Q x) :
    deriv (fun y => Q y / W y) x =
      -(deriv (fun z => Real.log (W z)) x - deriv Q x / Q x) * (Q x / W x) := by
  have hW : W x ≠ 0 := (Real.exp_pos _).ne'
  have hx := ((contDiff_cirPriceBandWeight 0).differentiable (by simp) x).hasDerivAt
  have hd := (hQ.differentiable (by simp) x).hasDerivAt
  refine (hd.div hx hW).deriv.trans ?_
  rw [(hx.log hW).deriv]
  field_simp [hW,hq.ne']
  ring

variable {a b T : ℝ}
local notation "I" => Icc (0 : ℝ) T

private theorem massPriceProfile_gaussian_smooth (hb : 1 ≤ b) (a t : ℝ) :
    ContDiff ℝ ∞ (cirGaussianCompensatedPriceDensityAt a b t) := by
  let v := (a*t).toNNReal
  exact contDiff_cirConvolvedStationaryPriceDensity hb (gaussianReal ((v : ℝ)/2) v)

private theorem massPriceProfile_gaussian_pos (hb : 1 ≤ b) (a t x : ℝ) :
    0 < cirGaussianCompensatedPriceDensityAt a b t x := by
  let v := (a*t).toNNReal
  exact (cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal ((v : ℝ)/2) v)).1 x

theorem contDiff_cirGaussianMassPriceProfile (hb : 1 ≤ b) (a t : ℝ) :
    ContDiff ℝ ∞ (cirGaussianMassPriceProfile a b t) :=
  (massPriceProfile_gaussian_smooth hb a t).div (contDiff_cirPriceBandWeight 0)
    (fun _ => (Real.exp_pos _).ne')

theorem contDiff_cirStationaryMassPriceProfile (b : ℝ) :
    ContDiff ℝ ∞ (cirStationaryMassPriceProfile b) :=
  ((contDiff_cirStationaryPriceDensity b).of_le le_top).div (contDiff_cirPriceBandWeight 0)
    (fun _ => (Real.exp_pos _).ne')

/-- The localization correction cancels the price derivative of the mass test. -/
theorem deriv_cirGaussianMassPriceProfile (ha : 0 < a) (hb : 1 ≤ b) (t : I) (x : ℝ) :
    deriv (cirGaussianMassPriceProfile a b t) x =
      -cirGaussianCompensatedOperatorPriceScorePath ha.le hb 0 t x *
        cirGaussianMassPriceProfile a b t x := by
  rw [cirGaussianCompensatedOperatorPriceScorePath_eq_logDeriv]
  exact massPriceProfile_deriv _ (massPriceProfile_gaussian_smooth hb a t) x
    (massPriceProfile_gaussian_pos hb a t x)

theorem deriv_cirStationaryMassPriceProfile (hb : 1 ≤ b) (t : I) (x : ℝ) :
    deriv (cirStationaryMassPriceProfile b) x =
      -cirStationaryOperatorPriceScorePath (zero_le_one.trans hb) 0 t x *
        cirStationaryMassPriceProfile b x := by
  rw [cirStationaryOperatorPriceScorePath_apply hb]
  exact massPriceProfile_deriv _ ((contDiff_cirStationaryPriceDensity b).of_le le_top) x
    ((cirStationaryPriceDensity_positive_and_mass hb).1 x)

/-- Continuity also holds at the initial date. -/
theorem continuous_cirGaussianMassPriceProfile (hb : 1 ≤ b) (a x : ℝ) :
    Continuous (fun t => cirGaussianMassPriceProfile a b t x) := by
  have he := continuous_cirGaussianCompensatedPriceDensity_varianceJet hb 0 x
  simp only [iteratedDeriv_zero] at he
  exact (he.comp (continuous_const.mul continuous_id)).div_const (W x)

theorem continuous_cirStationaryMassPriceProfile (b x : ℝ) :
    Continuous (fun _ : ℝ => cirStationaryMassPriceProfile b x) := continuous_const

/-- The time derivative equals the reaction coefficient times the price profile. -/
theorem hasDerivAt_cirGaussianMassPriceProfile_time (ha : 0 < a) (hb : 1 ≤ b)
    (t : I) (ht : 0 < t.val) (x : ℝ) :
    HasDerivAt (fun u => cirGaussianMassPriceProfile a b u x)
      (cirGaussianCompensatedReactionPath ha.le hb t x * cirGaussianMassPriceProfile a b t x) t.val := by
  have hd := (hasDerivAt_cirGaussianCompensatedPriceDensityAt_current ha hb ht x).2
  rw [cirGaussianCompensatedReactionPath_eq_timeScore ha hb t ht x,hd.deriv]
  have hz := (massPriceProfile_gaussian_pos hb a t x).ne'
  unfold cirGaussianMassPriceProfile
  rw [← mul_div_assoc,div_mul_cancel₀ _ hz]
  exact hd.div_const (W x)

theorem hasDerivAt_cirStationaryMassPriceProfile_time (b t x : ℝ) :
    HasDerivAt (fun _ : ℝ => cirStationaryMassPriceProfile b x)
      (0 * cirStationaryMassPriceProfile b x) t := by
  rw [zero_mul]
  exact hasDerivAt_const _ _

/-- A common price and first derivative bound on the entire finite horizon. -/
theorem exists_cirGaussianMassPriceProfile_bound (ha : 0 < a) (hb : 1 ≤ b) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ‖cirGaussianMassPriceProfile a b t x‖ ≤ B ∧
      ‖deriv (cirGaussianMassPriceProfile a b t) x‖ ≤ B := by
  let C := (∫ z, cirStationaryRawPriceDensity b z)⁻¹
  let K := C * (Real.exp (a*T) + 1)
  let L := cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb 0
  have hC : 0 ≤ C := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  have hK : 0 ≤ K := mul_nonneg hC (by positivity)
  refine ⟨max K (‖L‖*K), hK.trans (le_max_left _ _), ?_⟩
  intro t x
  let v := (a*t.val).toNNReal
  have hv : (v : ℝ) ≤ a*T := by
    rw [show (v : ℝ) = a*t.val from Real.coe_toNNReal _ (mul_nonneg ha.le t.property.1)]
    exact mul_le_mul_of_nonneg_left t.property.2 ha.le
  have hw : 0 < W x := Real.exp_pos _
  have hq : ‖cirGaussianMassPriceProfile a b t x‖ ≤ K := by
    unfold cirGaussianMassPriceProfile
    rw [Real.norm_of_nonneg (div_nonneg (massPriceProfile_gaussian_pos hb a t x).le hw.le)]
    exact (div_le_iff₀ hw).mpr ((cirGaussianCompensatedPriceDensity_le_priceBand hb v x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_left (Real.exp_le_exp.mpr hv) 1) hC) hw.le))
  refine ⟨hq.trans (le_max_left _ _),?_⟩
  rw [deriv_cirGaussianMassPriceProfile ha hb t x,norm_mul,norm_neg]
  have hl := ((L t).norm_coe_le_norm x).trans (ContinuousMap.norm_coe_le_norm L t)
  exact (mul_le_mul hl hq (norm_nonneg _) (norm_nonneg _)).trans (le_max_right _ _)

theorem exists_cirStationaryMassPriceProfile_bound (hb : 1 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖cirStationaryMassPriceProfile b x‖ ≤ B ∧
      ‖deriv (cirStationaryMassPriceProfile b) x‖ ≤ B := by
  have he : cirStationaryMassPriceProfile b = cirGaussianMassPriceProfile 1 b 0 := by
    funext x
    simp only [cirStationaryMassPriceProfile,cirGaussianMassPriceProfile,
      cirGaussianCompensatedPriceDensityAt,mul_zero,Real.toNNReal_zero,cirGaussianCompensatedPriceDensity_zero]
  rw [he]
  obtain ⟨B,hB,h⟩ := exists_cirGaussianMassPriceProfile_bound zero_lt_one hb 0
  exact ⟨B,hB,h ⟨0,left_mem_Icc.mpr le_rfl⟩⟩

end DufetelleMath.MathematicalFinance
