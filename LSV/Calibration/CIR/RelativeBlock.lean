/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeFields

/-!
# Flux blocks from the fractional estimates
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

open Flux (line cost)
variable {W V : ℕ → Field}


theorem Paid.add {f g : ℝ → ℝ} (hf : Paid τ B f) (hg : Paid τ C g) :
    Paid τ (B+C) (fun t => f t+g t) := by
  refine ⟨hf.1.fun_add hg.1,?_⟩
  rw [integral_add hf.1 hg.1,add_mul]
  exact add_le_add hf.2 hg.2

theorem on_band (hp : Power Q τ m B (err J s W n)) (hv : Power Q τ m C (dx s V n))
    (hm : 2 ≤ m) (hQ : Continuous Q) (hτ : 0 < τ) (ht : 2*τ ≤ T)
    (hj : Measurable J) (hw : Measurable (W n)) (hv' : Measurable (V n))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)),
      Integrable (line J t) (Q t : Measure ℝ) ∧
      SectionDerivative univ (fun x => q (t,x)*W n (t,x)) (fun x => q (t,x)*V n (t,x))) :
    (∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), Valid Q q J m s W V n t) ∧
      Paid τ (B+(T^m+C)) (fun t => t^m * cost m s Q J W V n t) := by
  obtain ⟨hi,hh⟩ := hv.square hm hQ (hv'.div_const _) hτ ht
  refine ⟨?_,?_⟩
  · filter_upwards [hp.1,hi,hd] with t he hx ht'
    have h₁ := (low_moments hm (u := fun x => err J s W n (t,x))
      (((hj.sub hw).div_const _).comp (measurable_const.prodMk measurable_id)) he).1
    have hr := radius_pos n
    refine ⟨ht'.2,?_,?_,he,hx.2⟩
    · refine (ht'.1.sub (h₁.const_mul (radius n^s))).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply,line,err,mul_div_cancel₀ _ (rpow_pos_of_pos hr s).ne',sub_sub_cancel]
    refine (hx.1.const_mul (radius n^(s-1))).congr (ae_of_all _ fun x => ?_)
    exact mul_div_cancel₀ _ (rpow_pos_of_pos hr _).ne'
  simp only [Flux.cost,Flux.amount,mul_add]
  exact hp.2.add hh

include H hQ in
theorem blocks (hm : 2 ≤ m) (hs : 0 < s) (hd : 0 < d) (hM : 0 < M)
    (h : PairBounds D.T (m:ℝ) s d M Q P.q (Score.J D P)) :
    ∃ B > 0, ∀ τ > 0, 2*τ ≤ D.T → OnBand Q P.q (Score.J D P) m s B τ
      (approx Q P.q (Score.J D P) d τ) (diff Q P.q (Score.J D P) d τ) := by
  have ht₀ := D.T_pos
  have hc : 0 < factor s d := by have := sub_pos.mpr (ratio_range hs).2; unfold factor; positivity
  refine ⟨(2*√D.T)^(m:ℝ)*M + (D.T^m + (2*(factor s d)⁻¹)^(m:ℝ)*M),by positivity,?_⟩
  intro τ hτ ht n
  have hj := Score.measurable P
  obtain ⟨he,hv⟩ := h.fields P hQ.1 hj hs hd hM hτ ht n
  obtain ⟨hu,hv'⟩ := smooth_meas hQ.1 hj (width d τ n)
  refine on_band he hv hm hQ.1 hτ ht hj (hu.div P.measurable) (hv'.div P.measurable) ?_
  have hi := Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc hτ.le ht)
  filter_upwards [ae_mono hi (Fisher.sections H P hQ)] with t hs'
  refine ⟨hs'.flux,?_⟩
  have hh (x : ℝ) := (P.positive t hs'.good.1 x).ne'
  simp only [approx,diff,mul_div_cancel₀ _ (hh _)]
  exact smooth_pair H P hs' (width_pos hd hτ n)

end Morrey

end
end LSV.Calibration.CIR
