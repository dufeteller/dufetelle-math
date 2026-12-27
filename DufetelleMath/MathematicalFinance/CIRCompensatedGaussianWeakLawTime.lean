/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianWeakEquation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Time differentiation of compensated physical law against compact joint tests. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical reference differentiates under the integral of each compact interior joint test. -/
theorem hasDerivAt_cirCompensatedGaussianProduct_testIntegral {a b ν rate t : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (ht : 0 < t)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφC : HasCompactSupport φ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) :
    let I := cirCompensatedGammaStripIntegral ν rate
    let q := cirGaussianCompensatedPriceDensityAt a b
    HasDerivAt (fun s => I (fun z => q s z.1*φ z))
      (I (fun z => deriv (fun s => q s z.1) t*φ z)) t := by
  intro I q
  let μ := (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))
  let π := gammaPDFReal ν rate
  let u (z : ℝ × ℝ) := φ z*π z.2
  let F (s : ℝ) (z : ℝ × ℝ) := q s z.1*φ z*π z.2
  let F' (s : ℝ) (z : ℝ × ℝ) := deriv (fun r => q r z.1) s*φ z*π z.2
  let B := (∫ x, cirStationaryRawPriceDensity b x)⁻¹
  have hu : Integrable u μ := integrable_cirGamma_compactJointProfile hφ hφC hφI ν rate
  have hB : 0 ≤ B := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  have hQ (s : ℝ) : Continuous (q s) := by
    change Continuous (cirGaussianCompensatedPriceDensity b (a*s).toNNReal)
    exact (cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal (((a*s).toNNReal : ℝ)/2) (a*s).toNNReal)).2.1
  have hPos (s x : ℝ) : 0 < q s x :=
    (cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal (((a*s).toNNReal : ℝ)/2) (a*s).toNNReal)).1 x
  have hB' (s x : ℝ) : q s x ≤ B := by
    let P := gaussianReal (((a*s).toNNReal : ℝ)/2) (a*s).toNNReal
    have hb' (z : ℝ) : cirStationaryPriceDensity b z ≤ B := by
      change B*Real.exp (-b*Real.sqrt (1+z^2)) ≤ B
      have he : -b*Real.sqrt (1+z^2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hb)) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr he) hB).trans_eq (mul_one B)
    change (∫ y, cirStationaryPriceDensity b (x+y) ∂P) ≤ B
    exact (integral_mono (integrable_cirStationaryPriceDensity_translate hb P x)
      (integrable_const B) (fun y => hb' (x+y))).trans_eq (by simp)
  obtain ⟨C,hC,hTime⟩ := exists_cirGaussianCompensatedPriceDensityAt_timeScore_bound hb
  have hTimeB (s x : ℝ) (hs : 0 < s) : ‖deriv (fun r => q r x) s‖ ≤ a*C*B := by
    have he := hTime ha hs x
    change |deriv (fun r => q r x) s/q s x| ≤ a*C at he
    rw [abs_div,abs_of_pos (hPos s x),div_le_iff₀ (hPos s x)] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hB' s x) (mul_nonneg ha.le hC))
  have hFm (s : ℝ) : Integrable (F s) μ :=
    integrable_cirGamma_compactJointProfile (((hQ s).comp continuous_fst).mul hφ) hφC.mul_left
      (tsupport_mul_subset_right.trans hφI) ν rate
  have hQdt : Continuous (fun x => deriv (fun s => q s x) t) := by
    have he (x : ℝ) : deriv (fun s => q s x) t = deriv (cirGaussianCompensatedPriceCurrent a b t) x :=
      (hasDerivAt_cirGaussianCompensatedPriceDensityAt_current ha hb ht x).2.deriv
    let v := (a*t).toNNReal
    have hq : ContDiff ℝ ∞ (q t) := contDiff_cirConvolvedStationaryPriceDensity hb (gaussianReal ((v : ℝ)/2) v)
    have hJ : ContDiff ℝ ∞ (cirGaussianCompensatedPriceCurrent a b t) :=
      (hq.add (contDiff_infty_iff_deriv.mp hq).2).const_smul (a/2)
    rw [funext he]
    exact hJ.continuous_deriv (by simp)
  have hF't : Integrable (F' t) μ :=
    integrable_cirGamma_compactJointProfile ((hQdt.comp continuous_fst).mul hφ) hφC.mul_left
      (tsupport_mul_subset_right.trans hφI) ν rate
  have hDif : HasDerivAt (fun s => ∫ z, F s z ∂μ) (∫ z, F' t z ∂μ) t := by
    have hDom : Integrable (fun z => (a*C*B)*‖u z‖) μ := hu.norm.const_mul _
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (s := Ioi 0)
      (Ioi_mem_nhds ht) (Eventually.of_forall (fun s => (hFm s).aestronglyMeasurable))
      (hFm t) hF't.aestronglyMeasurable ?_ hDom ?_).2
    · exact ae_of_all _ fun z s hs => by
        change ‖deriv (fun r => q r z.1) s*φ z*π z.2‖ ≤ _
        rw [mul_assoc,norm_mul]
        exact mul_le_mul_of_nonneg_right (hTimeB s z.1 hs) (norm_nonneg _)
    · exact ae_of_all _ fun z s hs => by
        have he := (hasDerivAt_cirGaussianCompensatedPriceDensityAt_current ha hb hs z.1).2
        change HasDerivAt (fun w => q w z.1*φ z*π z.2) (deriv (fun w => q w z.1) s*φ z*π z.2) s
        rw [he.deriv]
        exact (he.mul_const (φ z)).mul_const (π z.2)
  exact hDif

end DufetelleMath.MathematicalFinance
