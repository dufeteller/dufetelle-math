/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingGradient

/-!
# The variance commutator only costs one spatial derivative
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

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable {b : Field} {s : ℝ}

namespace Transport
variable (A : Transport d)

variable {q} {t : ℝ} (h : Section d q t) (ha : ∀ x, A.a (t,x) = d.a (t,x))


include h ha in
theorem velocity_identity (hδ : 0 < δ) (x : ℝ) :
    A.velocity q (kernel δ) (t,x) - d.a (t,x)*rate H Q δ (t,x) =
      ∫ y, kernel δ (x-y)*A.source q (t,y) +
        deriv (kernel δ) (x-y)*((d.a (t,y)-d.a (t,x))*Score.J d q (t,y)/2)
        ∂(Q t : Measure ℝ) := by
  have hc := (kernel_smooth δ).continuous
  have hd := (contDiff_infty_iff_deriv.mp (kernel_smooth δ)).2.continuous
  have hk := kernel_compact hδ
  have hi {b : Field} (hb : Bdd b) :
      Integrable (fun y => Score.J d q (t,y)*b (t,y)/2) (Q t : Measure ℝ) := by
    obtain ⟨_,_,hh⟩ := hb.bound
    exact (h.flux.mul_bdd (hb.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun _ => hh _)).div_const _
  have hu : Integrable (fun y => A.source q (t,y)) (Q t : Measure ℝ) :=
    (section_integrable A.temporal t (Q t)).sub (hi A.spatial)
  have hv : Integrable (fun y => A.drift q (t,y)) (Q t : Measure ℝ) := hi A.mult.bound
  rw [velocity,Section.rate_eq H h hδ x]
  unfold averageLaw scalarMeasureConvolution
  erw [← integral_add (convolution_integrable hc hk hu x) (convolution_integrable hd hk.deriv hv x),
    ← integral_div,← integral_const_mul,← integral_sub
      ((convolution_integrable hc hk hu x).fun_add (convolution_integrable hd hk.deriv hv x))
      (((convolution_integrable hd hk.deriv h.flux x).div_const 2).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [drift,ha]
  ring

def budget (H : V5.Target d) (C D : ℝ) := C + Score.constant H * (D+|H.K|)

theorem constant_nonneg : 0 ≤ Score.constant H := by unfold Score.constant; positivity

variable {C D : ℝ}
include h ha in
theorem velocity_bound (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hu : ∀ z, |A.r z| ≤ C) (hv : ∀ z, |A.u z| ≤ D) (hδ : 0 < δ) (x : ℝ) :
    |A.velocity q (kernel δ) (t,x) - d.a (t,x)*rate H Q δ (t,x)| ≤
      budget H C D * large δ q (t,x) := by
  rw [A.velocity_identity H h ha hδ x]
  apply h.large_bound hδ x
  filter_upwards [Score.growth H q h.good.1] with y hy
  have hj : |Score.J d q (t,y)| ≤ Score.constant H * size q (t,y) := hy
  have hz := constant_nonneg H
  have hp := size_nonneg q (t,y)
  constructor
  · unfold source
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hk := mul_le_mul hj (hv (t,y)) (abs_nonneg _) (mul_nonneg hz hp)
    have hm := le_mul_of_one_le_right hc
      (show 1 ≤ size q (t,y) from le_add_of_nonneg_right (abs_nonneg _))
    unfold budget
    nlinarith only [hk,hm,hu (t,y),mul_nonneg (mul_nonneg hz hp) hd,
      mul_nonneg (mul_nonneg hz hp) (abs_nonneg H.K)]
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm (d.a _)]
  have hl := (H.lip t (Ioc_subset_Icc_self h.good.1) x y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self H.K) (abs_nonneg _))
  have hk := mul_le_mul hl hj (abs_nonneg _) (by positivity)
  have he : |H.K| * Score.constant H ≤ budget H C D := by
    unfold budget
    nlinarith [mul_nonneg hz hd]
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp) (abs_nonneg (x-y))
  nlinarith only [hk,hw,mul_nonneg (mul_nonneg (abs_nonneg H.K) (abs_nonneg (x-y)))
    (mul_nonneg hz hp)]

end Transport

end Fisher

end
end LSV.Calibration.CIR
