/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceMass

/-!
# Contraction estimates for spatial smoothing of signed fluxes
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}

open V5 (mesh mesh_pos mesh_limit)
variable {b : Field}

variable (hQ : Continuous Q)


def gap (T : ℝ) (f g : Field) := ∫ z, |f z - g z| ∂plane T

theorem gap_triangle (hf : Integrable f (plane T)) (hg : Integrable g (plane T))
    (hb : Integrable b (plane T)) :
    gap T f b ≤ gap T f g + gap T g b := by
  unfold gap
  erw [← integral_add (hf.sub hg).abs (hg.sub hb).abs]
  exact integral_mono (hf.sub hb).abs ((hf.sub hg).abs.add (hg.sub hb).abs)
    fun z => abs_sub_le _ _ _

theorem contract (hδ : 0 < δ) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f (occupation T Q hQ)) (hj : Integrable g (occupation T Q hQ)) :
    gap T (smoothed Q f δ) (smoothed Q g δ) ≤ ∫ z, |f z - g z| ∂occupation T Q hQ := by
  obtain ⟨hl,he⟩ := average_integral hQ (kernel_smooth _).continuous.measurable (kernel_integrable hδ)
    (continuous_abs.measurable.comp (hf.sub hg)) (hi.sub hj).abs
  rw [kernel_mass hδ,one_mul] at he
  refine le_trans ?_ he.le
  have ha := (average_integral hQ (kernel_smooth _).continuous.measurable (kernel_integrable hδ) hf hi).1
  have hb := (average_integral hQ (kernel_smooth _).continuous.measurable (kernel_integrable hδ) hg hj).1
  apply integral_mono_ae (ha.sub hb).abs hl
  have hu := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.1
  have hv := (Measure.integrable_compProd_iff hj.aestronglyMeasurable).mp hj |>.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hu.and hv)] with ⟨s,x⟩ hx
  have hc := (kernel_smooth δ).continuous
  have hk := kernel_compact hδ
  change |(∫ y, kernel δ (x-y)*f (s,y) ∂(Q s : Measure ℝ)) -
    (∫ y, kernel δ (x-y)*g (s,y) ∂(Q s : Measure ℝ))| ≤ _
  erw [← integral_sub (convolution_integrable hc hk hx.1 x)
    (convolution_integrable hc hk hx.2 x),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (kernel_nonneg hδ _)]
  rfl

theorem exact_gap :
    gap T (exactDensity q g) (exactDensity q f) = ∫ z, |f z - g z| ∂occupation T Q hQ := by
  rw [(density_transfer q hQ _).2]
  apply integral_congr_ae
  filter_upwards [dates T] with z hz
  rw [exactDensity,exactDensity,← mul_sub,abs_mul,abs_of_pos (q.positive _ hz z.2),abs_sub_comm]

end Fisher

end
end LSV.Calibration.CIR
