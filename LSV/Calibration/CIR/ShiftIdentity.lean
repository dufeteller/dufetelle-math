/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftSegment

/-!
# Exact increment of the smoothed flux on either side of the price
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open LSV.Interval (PriceDensity)
open V5 (Elliptic PriceEquation band scoreCost measurable_scoreCost)
open Flux (radius radius_pos radius_le)
namespace Morrey

variable {T p R d s B M L τ e x y t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
  {q : PriceDensity T Q} {z : Pt} {a f g J : Field} {n : ℕ}

variable {D : V5.Data} {P : PriceDensity D.T Q} {δ : ℝ}


open V5 (weighted weighted_dx)
open Fisher (smoothed kernel kernel_smooth kernel_compact)

theorem smooth_increment (H : V5.Target D) (h : Fisher.Section D P t) (hδ : 0 < δ)
    (x y : ℝ) :
    smoothed Q (Score.J D P) δ (t,y+x) - smoothed Q (Score.J D P) δ (t,y) =
      x * segment x (gradient Q (Score.J D P) δ) (t,y) := by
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
  let f (z : ℝ) := smoothed Q (Score.J D P) δ (t,z)
  let g (z : ℝ) := gradient Q (Score.J D P) δ (t,z)
  have hf : ∀ z, HasDerivAt f (g z) z := by
    unfold f g
    simp_rw [he,he']
    exact fun z => (weighted_dx Q hc hk H.elliptic.coeff_bdd t z).const_mul 2
  have hg : Continuous g := by
    unfold g
    simp_rw [he']
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun w =>
      (weighted_dx Q hd hk.deriv H.elliptic.coeff_bdd t w).continuousAt)
  change f (y+x)-f y = x * ∫ u in Ioc (0:ℝ) 1, g (y+x*u)
  rw [← intervalIntegral.integral_of_le zero_le_one,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul,mul_zero,add_zero,mul_one]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z)
    (hg.intervalIntegrable _ _)).symm

theorem segment_scaled (Q : ℝ → ProbabilityMeasure ℝ) (J : Field) (s d τ : ℝ)
    (n : ℕ) (x : ℝ) (z : Pt) :
    segment x (scaledSlope Q J s d τ n) z =
      factor s d * √τ * (segment x (slopes Q J d τ n) z / radius n^(s-1)) := by
  unfold segment translateX scaledSlope
  rw [integral_const_mul,integral_div]

theorem residual_meas (hQ : Continuous Q) (hJ : Measurable J) (hq : Measurable f) :
    Measurable (residual s (values Q J d τ) n (fun z => f z*J z)) :=
  ((hq.mul hJ).sub (smooth_meas hQ hJ _).1).div_const _

theorem scaled_meas (hQ : Continuous Q) (hJ : Measurable J) :
    Measurable (scaledSlope Q J s d τ n) :=
  measurable_const.mul ((smooth_meas hQ hJ _).2.div_const _)

end Morrey

end
end LSV.Calibration.CIR
