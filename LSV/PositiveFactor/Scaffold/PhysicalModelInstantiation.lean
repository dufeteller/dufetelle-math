/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.ExactConditionalSlices
import LSV.PositiveFactor.Scaffold.CompactMartingaleBridge
import LSV.PositiveFactor.Scaffold.ExactCalibrationPrice

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- Use a regularized record only as carrier of the fixed a, ell and rho.
The true physical diffusion is built from s, not from d.eta. -/
def positiveModelMoment (d : OriginalLSVCoefficientValues) (p : PositiveSpaceTime → ℝ) : ℝ × ℝ → ℝ :=
  d.wholeSpaceConditionalMoment p

theorem positive_model_moment_measurable (d : OriginalLSVCoefficientValues) (p : PositiveSpaceTime → ℝ)
    (hp : Measurable p) : Measurable (positiveModelMoment d p) := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  exact Calibration.completedConditionalMoment_measurable (ν := volume)
    (p ∘ e) (fun w : (ℝ × ℝ) × ℝ => Real.exp (d.ell (e w)))
    (hp.comp e.measurable) (d.ell_measurable.exp.comp e.measurable)

theorem positive_model_moment_pos (d : OriginalLSVCoefficientValues) (p : PositiveSpaceTime → ℝ)
    (tx : ℝ × ℝ) : 0 < positiveModelMoment d p tx :=
  Calibration.completedConditionalMoment_positive _ _ tx

def positiveCompletedCorrelation (d : OriginalLSVCoefficientValues) (w : PositiveSpaceTime) : ℝ :=
  if w.1 ∈ Icc 0 d.T then d.rho (w.1,(w.2.1,Real.log (repairFactor w.2.2))) else 0

theorem positive_completed_correlation_measurable (d : OriginalLSVCoefficientValues) :
    Measurable (positiveCompletedCorrelation d) := by
  exact (d.rho_measurable.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((repairFactor_measurable.comp measurable_snd.snd).log)))).piecewise
    (measurableSet_Icc.preimage measurable_fst) measurable_const

theorem positive_completed_correlation_bound (d : OriginalLSVCoefficientValues) (w : PositiveSpaceTime) :
    |positiveCompletedCorrelation d w| ≤ d.rhoStar := by
  unfold positiveCompletedCorrelation
  split
  · rename_i ht
    exact d.rho_bound w.1 ht _ _
  · simpa only [abs_zero] using d.rhoStar_nonneg

/-- Extend s by 1 away from the time interval and mu by the existing
positive-state repair. Both extensions are irrelevant on positive paths. -/
def positiveSafeS (d : OriginalLSVCoefficientValues) (s : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  if w.1 ∈ Icc 0 d.T then s w else 1

theorem positive_safe_s_measurable (d : OriginalLSVCoefficientValues) (s : ℝ × ℝ → ℝ)
    (hs : Measurable s) : Measurable (positiveSafeS d s) :=
  hs.piecewise (measurableSet_Icc.preimage measurable_fst) measurable_const

theorem positive_safe_s_pos (d : OriginalLSVCoefficientValues) (s : ℝ × ℝ → ℝ)
    (hs : ∀ t ∈ Icc 0 d.T, ∀ y, 0 < y → 0 < s (t,y))
    (t y : ℝ) (hy : 0 < y) : 0 < positiveSafeS d s (t,y) := by
  unfold positiveSafeS
  split
  · rename_i ht
    exact hs t ht y hy
  · norm_num

def positiveCompletedDrift (μ : ℝ × ℝ → ℝ) (w : PositiveSpaceTime) : ℝ :=
  μ (w.1,repairFactor w.2.2)

theorem positive_completed_drift_measurable (μ : ℝ × ℝ → ℝ) (hμ : Measurable μ) :
    Measurable (positiveCompletedDrift μ) :=
  hμ.comp (measurable_fst.prodMk (repairFactor_measurable.comp measurable_snd.snd))

def positiveModelField (d : OriginalLSVCoefficientValues) (p : PositiveSpaceTime → ℝ) (hp : Measurable p)
    (μ s : ℝ × ℝ → ℝ) (hμ : Measurable μ) (hs : Measurable s) : PlanarCoefficientField :=
  positivePhysicalField (positivePriceVariance d (positiveModelMoment d p))
    (positiveFactorVariance (positiveSafeS d s)) (positiveCompletedDrift μ) (positiveCompletedCorrelation d)
    (positive_price_variance_measurable d _ (positive_model_moment_measurable d p hp))
    (positive_factor_variance_measurable _ (positive_safe_s_measurable d s hs))
    (positive_completed_drift_measurable μ hμ) (positive_completed_correlation_measurable d)

/-- Identify all four physical coefficients on the log cylinder. In particular
rho is pulled back exactly, and the factor variance is s² exp(z). -/
theorem positive_model_field_pullback (d : OriginalLSVCoefficientValues)
    (p : PositiveSpaceTime → ℝ) (hp : Measurable p) (μ s : ℝ × ℝ → ℝ)
    (hμ : Measurable μ) (hs : Measurable s) (w : PositiveSpaceTime) (ht : w.1 ∈ Icc 0 d.T) :
    let A := d.wholeSpaceEffectiveVariance p w
    let B := s (w.1,Real.exp w.2.2)^2*Real.exp w.2.2
    let c := positiveModelField d p hp μ s hμ hs
    c.drift 0 (spaceTimeExp w) = -A/2 ∧
      c.drift 1 (spaceTimeExp w) = μ (w.1,Real.exp w.2.2) ∧
      c.covariance 0 (spaceTimeExp w) = A ∧
      c.covariance 1 (spaceTimeExp w) = d.rho w*Real.sqrt A*Real.sqrt B ∧
      c.covariance 2 (spaceTimeExp w) = B := by
  have ha := positive_price_variance_actual d (positiveModelMoment d p)
    w.1 w.2.1 (Real.exp w.2.2) ht (Real.exp_pos _)
  have he : positivePriceVariance d (positiveModelMoment d p) (spaceTimeExp w) = d.wholeSpaceEffectiveVariance p w := by
    simpa only [spaceTimeExp,Real.log_exp,positiveModelMoment,OriginalLSVCoefficientValues.wholeSpaceEffectiveVariance] using ha
  have hy : repairFactor (Real.exp w.2.2) = Real.exp w.2.2 := repairFactor_eq _ (Real.exp_pos _)
  have hb : positiveFactorVariance (positiveSafeS d s) (spaceTimeExp w) =
      s (w.1,Real.exp w.2.2)^2*Real.exp w.2.2 := by
    simp [positiveFactorVariance,positiveSafeS,spaceTimeExp,ht,hy]
  have hr : positiveCompletedCorrelation d (spaceTimeExp w) = d.rho w := by
    simp [positiveCompletedCorrelation,spaceTimeExp,ht,hy,Real.log_exp]
  have hm : positiveCompletedDrift μ (spaceTimeExp w) = μ (w.1,Real.exp w.2.2) := by
    simp [positiveCompletedDrift,spaceTimeExp,hy]
  dsimp only
  refine ⟨congrArg (fun a : ℝ => -a/2) he,hm,he,?_,hb⟩
  change positiveCompletedCorrelation d (spaceTimeExp w)*
    Real.sqrt (positivePriceVariance d (positiveModelMoment d p) (spaceTimeExp w))*
    Real.sqrt (positiveFactorVariance (positiveSafeS d s) (spaceTimeExp w)) = _
  rw [hr,he,hb]

end
end LSV.PositiveFactor.Scaffold
