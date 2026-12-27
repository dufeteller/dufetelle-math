/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.PhysicalCoefficients
import LSV.PositiveFactor.Scaffold.GeneratorFluxBridge

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- Completed physical field. A and B are the two variance fields, already
positive everywhere (arbitrary positive completion off the physical domain).
No derivative or continuity of the input fields is required. -/
def positivePhysicalField (A B b ρ : PositiveSpaceTime → ℝ)
    (hA : Measurable A) (hB : Measurable B) (hb : Measurable b) (hρ : Measurable ρ) :
    PlanarCoefficientField where
  drift := ![fun w => -A w/2,b]
  covariance := ![A,fun w => ρ w*Real.sqrt (A w)*Real.sqrt (B w),B]
  drift_measurable := by
    intro i
    fin_cases i
    · exact hA.neg.div_const 2
    · exact hb
  covariance_measurable := by
    intro i
    fin_cases i
    · exact hA
    · exact (hρ.mul hA.sqrt).mul hB.sqrt
    · exact hB

theorem positive_field_diag (A B b ρ : PositiveSpaceTime → ℝ)
    (hA : Measurable A) (hB : Measurable B) (hb : Measurable b) (hρ : Measurable ρ)
    (hAp : ∀ w, 0 < A w) (hBp : ∀ w, 0 < B w) (i : Fin 2) (w : PositiveSpaceTime) :
    0 < (positivePhysicalField A B b ρ hA hB hb hρ).covariance
      (PlanarCoefficientField.coordinateCovarianceIndex i i) w := by
  fin_cases i
  · exact hAp w
  · exact hBp w

/-- Evaluate the actual variance on positive physical states. The normalization
V=exp ell is fixed, and M is the completed conditional moment, not a cutoff. -/
def positivePriceVariance (d : OriginalLSVCoefficientValues) (M : ℝ × ℝ → ℝ)
    (w : PositiveSpaceTime) : ℝ :=
  safeLocalVariance d (w.1,w.2.1)*Real.exp (d.ell (w.1,(w.2.1,Real.log (repairFactor w.2.2)))) /
    M (w.1,w.2.1)

theorem positive_price_variance_measurable (d : OriginalLSVCoefficientValues)
    (M : ℝ × ℝ → ℝ) (hM : Measurable M) : Measurable (positivePriceVariance d M) := by
  have hlog : Measurable (fun w : PositiveSpaceTime => (w.1,(w.2.1,Real.log (repairFactor w.2.2)))) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk ((repairFactor_measurable.comp measurable_snd.snd).log))
  exact (((safeLocalVariance_measurable d).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (d.ell_measurable.comp hlog).exp).div (hM.comp (measurable_fst.prodMk measurable_snd.fst))

theorem positive_price_variance_pos (d : OriginalLSVCoefficientValues)
    (M : ℝ × ℝ → ℝ) (hM : ∀ tx, 0 < M tx) (w : PositiveSpaceTime) :
    0 < positivePriceVariance d M w :=
  div_pos (mul_pos (safeLocalVariance_pos d _) (Real.exp_pos _)) (hM _)

theorem positive_price_variance_actual (d : OriginalLSVCoefficientValues)
    (M : ℝ × ℝ → ℝ) (t x y : ℝ) (ht : t ∈ Icc 0 d.T) (hy : 0 < y) :
    positivePriceVariance d M (t,(x,y)) = d.a (t,x)*Real.exp (d.ell (t,(x,Real.log y)))/M (t,x) := by
  simp [positivePriceVariance,safeLocalVariance,ht,repairFactor,hy]

/-- Positive completion uses y=1 on nonpositive states only. -/
def positiveFactorVariance (s : ℝ × ℝ → ℝ) (w : PositiveSpaceTime) : ℝ :=
  s (w.1,repairFactor w.2.2)^2*repairFactor w.2.2

theorem positive_factor_variance_measurable (s : ℝ × ℝ → ℝ) (hs : Measurable s) :
    Measurable (positiveFactorVariance s) := by
  exact ((hs.comp (measurable_fst.prodMk (repairFactor_measurable.comp measurable_snd.snd))).pow_const 2).mul
    (repairFactor_measurable.comp measurable_snd.snd)

theorem positive_factor_variance_pos (s : ℝ × ℝ → ℝ)
    (hs : ∀ t y, 0 < y → 0 < s (t,y)) (w : PositiveSpaceTime) :
    0 < positiveFactorVariance s w :=
  mul_pos (sq_pos_of_pos (hs _ _ (repairFactor_pos _))) (repairFactor_pos _)

theorem positive_factor_variance_sqrt (s : ℝ × ℝ → ℝ) (t x y : ℝ)
    (hy : 0 < y) (hs : 0 < s (t,y)) :
    Real.sqrt (positiveFactorVariance s (t,(x,y))) = s (t,y)*Real.sqrt y := by
  unfold positiveFactorVariance
  rw [repairFactor_eq y hy, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]

/-- Algebra for the genuine log generator. In particular b=mu/y-eta²/2
and physical B=eta²*y² cancel the Itô correction, even for eps>0. -/
theorem positive_factor_generator_chain (y η μ dy dyy : ℝ) (hy : 0 < y) :
    η^2*(y^2*dyy+y*dy)/2 + (μ/y-η^2/2)*(y*dy) =
      (η^2*y^2)*dyy/2 + μ*dy := by
  field_simp [hy.ne'] <;> ring

/-- Full pointwise generator under the log-to-physical change of variables. -/
theorem positive_log_generator_chain (A ρ y η μ dx dxx dxy dy dyy : ℝ)
    (hy : 0 < y) (hη : 0 ≤ η) :
    A*(dxx-dx)/2 + ρ*η*Real.sqrt A*(y*dxy) +
      η^2*(y^2*dyy+y*dy)/2 + (μ/y-η^2/2)*(y*dy) =
    A*(dxx-dx)/2 + ρ*Real.sqrt A*Real.sqrt (η^2*y^2)*dxy +
      (η^2*y^2)*dyy/2 + μ*dy := by
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg hη hy.le)]
  field_simp [hy.ne'] <;> ring

end
end LSV.PositiveFactor.Scaffold
