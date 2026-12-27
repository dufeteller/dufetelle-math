/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeBands

/-!
# From Lebesgue flux costs to probability moments on price slices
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

variable {J : Field} {A : ℝ≥0∞}

variable {g : Field} {m : ℕ}


theorem price_moment (P : PriceDensity T Q) (ht : t ∈ Ioc 0 T)
    (hf : Measurable f) (p : ℝ) (hc : 0 < c)
    (he : ∀ x, g (t,x) = c*(P.q (t,x)*f (t,x))) (hu : payment P.q g p t ≠ ⊤) :
    Integrable (fun x => |f (t,x)|^p) (Q t : Measure ℝ) ∧
    (∫ x, |f (t,x)|^p ∂(Q t : Measure ℝ)) = (payment P.q g p t).toReal/c^p := by
  let F (x : ℝ) := c^p*|f (t,x)|^p
  have hm : Measurable F := measurable_const.mul
    ((continuous_abs.measurable.comp (hf.comp (measurable_const.prodMk measurable_id))).pow_const _)
  have hh : (∫⁻ x, ENNReal.ofReal (F x) ∂(Q t : Measure ℝ)) = payment P.q g p t := by
    rw [← P.law t ht,lintegral_withDensity_eq_lintegral_mul _
      (P.continuous _ ht).measurable.ennreal_ofReal hm.ennreal_ofReal]
    refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
    have hx := P.positive _ ht x
    dsimp only [scoreCost,F,Pi.mul_apply]
    rw [← ENNReal.ofReal_mul hx.le,he,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos hx,
      Real.mul_rpow hc.le (by positivity),Real.mul_rpow hx.le (abs_nonneg _),
      Real.rpow_sub hx,Real.rpow_one]
    congr 1
    have := Real.rpow_pos_of_pos hx p
    field_simp
  have hp := Real.rpow_pos_of_pos hc p
  have hF : 0 ≤ᵐ[(Q t : Measure ℝ)] F := ae_of_all _ fun _ => mul_nonneg hp.le
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hi : Integrable F (Q t : Measure ℝ) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hF).mpr (hh.trans_lt (lt_top_iff_ne_top.mpr hu))⟩
  have heq : (fun x => |f (t,x)|^p) = fun x => F x/c^p :=
    funext fun x => (mul_div_cancel_left₀ _ hp.ne').symm
  rw [heq,integral_div,← hh,← ofReal_integral_eq_lintegral_ofReal hi hF,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hF)]
  exact ⟨hi.div_const _,rfl⟩

theorem scale_bound (hτ : 0 < τ) (hM : 0 < M) (hc : 0 < c)
    (hK : 0 < K) (hr : √τ ≤ K*c) (hp : 0 ≤ p) :
    (2*τ)^p*(M*τ^(1-p/2)/c^p) ≤ (2*K)^p*M*τ := by
  have h := rpow_le_rpow (sqrt_nonneg _) hr hp
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hτ.le,Real.mul_rpow hK.le hc.le,one_div,
    inv_mul_eq_div] at h
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hτ.le,Real.rpow_sub hτ,Real.rpow_one,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hK.le,show τ^p=τ^(p/2)*τ^(p/2) by
      rw [← Real.rpow_add hτ,add_halves]]
  have := Real.rpow_pos_of_pos hc p
  have := Real.rpow_pos_of_pos hτ (p/2)
  field_simp
  rwa [mul_comm (c^p)]

end Morrey

end
end LSV.Calibration.CIR
