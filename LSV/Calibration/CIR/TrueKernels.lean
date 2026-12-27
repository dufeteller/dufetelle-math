/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TrueBands
import LSV.Calibration.CIR.MeanSections
import LSV.Calibration.CIR.FluxScale

/-!
# Spatial derivative and dyadic increments of the approximating flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}


def gradient (Q : ℝ → ProbabilityMeasure ℝ) (J : Field) (δ : ℝ) :=
  averageLaw Q (deriv (kernel δ)) J

theorem smooth_meas (h : Continuous Q) (hf : Measurable f) (δ : ℝ) :
    Measurable (smoothed Q f δ) ∧ Measurable (gradient Q f δ) :=
  ⟨scalarMeasureConvolution_joint_measurable Q h _ (kernel_smooth _).continuous.measurable _ hf,
    scalarMeasureConvolution_joint_measurable Q h _
      (contDiff_infty_iff_deriv.mp (kernel_smooth _)).2.continuous.measurable _ hf⟩

include H in
theorem smooth_pair (h : Section D P t) (hδ : 0 < δ) :
    SectionDerivative univ (fun x => smoothed Q (Score.J D P) δ (t,x))
      (fun x => gradient Q (Score.J D P) δ (t,x)) := by
  let k := kernel δ
  let b := H.elliptic.coeff
  have hc := kernel_smooth δ
  have hk := kernel_compact hδ
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have he (x : ℝ) : smoothed Q (Score.J D P) δ (t,x) = 2*weighted Q b k (t,x) := by
    unfold weighted b k smoothed
    rw [Fisher.Section.flux_parts H h hc hk,sub_add_cancel]
    ring
  have he' (x : ℝ) : gradient Q (Score.J D P) δ (t,x) = 2*weighted Q b (deriv k) (t,x) := by
    unfold weighted b k gradient
    rw [Fisher.Section.flux_parts H h hd hk.deriv,sub_add_cancel]
    ring
  simp_rw [he,he']
  exact Stage.smooth_section
    (fun x => (weighted_dx Q hc hk H.elliptic.coeff_bdd t x).const_mul 2)
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (weighted_dx Q hd hk.deriv H.elliptic.coeff_bdd t x).continuousAt))

theorem step_apply (hδ : 0 < δ) (hf : Integrable (fun y => f (t,y)) (Q t : Measure ℝ)) (a x : ℝ) :
    averageLaw Q (stepTest a δ) f (t,x) = a*(smoothed Q f (δ/2) (t,x)-smoothed Q f δ (t,x)) := by
  have h (b : ℝ) (hb : 0 < b) :=
    convolution_integrable (kernel_smooth b).continuous (kernel_compact hb) hf x
  unfold smoothed averageLaw scalarMeasureConvolution stepTest
  rw [← integral_sub (h _ (half_pos hδ)) (h _ hδ),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

theorem slope_apply (a x : ℝ) :
    averageLaw Q (slopeTest a δ) f (t,x) = a*δ*gradient Q f δ (t,x) := by
  unfold gradient averageLaw scalarMeasureConvolution slopeTest
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => mul_assoc ..)

end Morrey

end
end LSV.Calibration.CIR
