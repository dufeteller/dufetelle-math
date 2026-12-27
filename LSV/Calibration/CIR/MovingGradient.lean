/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingRegular
import LSV.Calibration.CIR.ReferenceSpatial

/-!
# Price derivative and lower ellipticity of the multiplier flow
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
theorem agree_average (k : ℝ → ℝ) (x : ℝ) :
    averageLaw Q k A.a (t,x) = averageLaw Q k H.elliptic.coeff (t,x) := by
  apply integral_congr_ae
  filter_upwards with y
  rw [ha,H.elliptic.coeff_eq (Ioc_subset_Icc_self h.good.1)]

include H h ha in
theorem lower (hδ : 0 < δ) (x : ℝ) :
    H.amin * base δ Q (t,x) ≤ smoothed Q A.a δ (t,x) := by
  have hc := (kernel_smooth δ).continuous
  have hk := kernel_compact hδ
  have hi := convolution_integrable hc hk (section_integrable (Bdd.const 1) t (Q t)) x
  have hj := convolution_integrable hc hk (section_integrable A.mult.bound t (Q t)) x
  unfold base averageLaw scalarMeasureConvolution
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul _) hj
  intro y
  dsimp only
  rw [mul_one,mul_comm,ha]
  exact mul_le_mul_of_nonneg_left (H.bounds t (Ioc_subset_Icc_self h.good.1) y).1 (kernel_nonneg hδ _)

include H h ha in
theorem gradient (hδ : 0 < δ) (x : ℝ) :
    |averageLaw Q (deriv (kernel δ)) A.a (t,x)| ≤
      (Score.constant H + |H.amax|)*small δ q (t,x) := by
  rw [A.agree_average H h ha,Section.flux_parts H h (kernel_smooth δ) (kernel_compact hδ),
    ← A.agree_average H h ha,add_mul]
  refine (abs_sub _ _).trans (add_le_add (h.small_bound hδ x (Score.growth H q h.good.1))
    (h.small_bound hδ x ?_))
  filter_upwards with y
  have hh := H.bounds t (Ioc_subset_Icc_self h.good.1) y
  rw [ha,abs_of_pos (H.amin_pos.trans_le hh.1)]
  exact hh.2.trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg _))))

include h in
theorem small_le_large (hδ : 0 < δ) (x : ℝ) : small δ q (t,x) ≤ large δ q (t,x) :=
  integral_mono (h.small_integrable hδ x) (h.large_integrable hδ x) fun _ =>
    mul_le_mul_of_nonneg_right (lobe_bounds hδ _).1 (size_nonneg _ _)

include h ha in
theorem rate_identity (δ x : ℝ) :
    averageLaw Q (deriv (deriv (kernel δ))) A.a (t,x) =
      2*rate H Q δ (t,x) - averageLaw Q (deriv (kernel δ)) A.a (t,x) := by
  rw [A.agree_average H h ha,A.agree_average H h ha,rate,weighted]
  ring

end Transport

end Fisher

end
end LSV.Calibration.CIR
