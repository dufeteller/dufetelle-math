/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeMoment

/-!
# Lower moments and the square of the normalized gradient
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


theorem low_moments (hm : 2 ≤ m) {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (hu : Measurable u) (hi : Integrable (fun x => |u x|^(m:ℝ)) μ) :
    Integrable u μ ∧ Integrable (fun x => u x^2) μ ∧
    (∫ x, u x^2 ∂μ) ≤ 1 + ∫ x, |u x|^(m:ℝ) ∂μ := by
  have hh (x : ℝ) : max |u x| (u x^2) ≤ 1+|u x|^(m:ℝ) := by
    rw [← sq_abs,Real.rpow_natCast]
    rcases le_total |u x| 1 with h|h
    · exact (max_le h (pow_le_one₀ (abs_nonneg _) h)).trans (le_add_of_nonneg_right (by positivity))
    exact (max_le (le_self_pow₀ h (by omega : m ≠ 0)) (pow_le_pow_right₀ h hm)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he := (integrable_const (1:ℝ)).fun_add hi
  have hs : Integrable (fun x => u x^2) μ := he.mono' (hu.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      ((le_max_right _ _).trans (hh x)))
  refine ⟨he.mono' hu.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_eq_abs _).trans_le ((le_max_left _ _).trans (hh x))),hs,?_⟩
  refine (integral_mono hs he (fun x => (le_max_right _ _).trans (hh x))).trans_eq ?_
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]

theorem Power.square (hp : Power Q τ m B f) (hm : 2 ≤ m) (hQ : Continuous Q)
    (hf : Measurable f) (hτ : 0 < τ) (ht : 2*τ ≤ T) :
    (∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), Integrable (fun x => f (t,x)) (Q t : Measure ℝ) ∧
      Integrable (fun x => f (t,x)^2) (Q t : Measure ℝ)) ∧
    Paid τ (T^m+B) (fun t => t^m * ∫ x, f (t,x)^2 ∂(Q t : Measure ℝ)) := by
  let G (t : ℝ) := t^m * ∫ x, f (t,x)^2 ∂(Q t : Measure ℝ)
  have hv := hp.1.mono fun t hi => low_moments hm
    (u := fun x => f (t,x)) (hf.comp (measurable_const.prodMk measurable_id)) hi
  have hg : Measurable G := (measurable_id.pow_const m).mul
    (scalar_narrow_pairing_measurable Q hQ _ (hf.pow_const 2)).measurable
  have hi := (integrable_const (T^m)).fun_add hp.2.1
  have hh : ∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), ‖G t‖ ≤ T^m+pricePower Q m f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hv] with t ht' hx
    have hu := hτ.trans ht'.1
    unfold G pricePower
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_left hx.2.2 (pow_nonneg hu.le m)).trans ?_
    rw [mul_add,mul_one]
    exact add_le_add_left (pow_le_pow_left₀ hu.le (ht'.2.trans ht) m) _
  have he := hi.mono' hg.aestronglyMeasurable hh
  refine ⟨hv.mono fun _ h => ⟨h.1,h.2.1⟩,he,?_⟩
  refine (integral_mono_ae he hi (hh.mono fun _ h => (le_norm_self _).trans h)).trans ?_
  rw [integral_add (integrable_const _) hp.2.1,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,
    show 2*τ-τ=τ by ring,max_eq_left hτ.le,add_mul,mul_comm τ]
  exact add_le_add_right hp.2.2 _

end Morrey

end
end LSV.Calibration.CIR
