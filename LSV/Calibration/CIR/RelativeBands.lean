/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RelativeScale

/-!
# Two uniform fractional estimates on each time band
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


def PairBounds (T p s d M : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (q J : Field) :=
  ∀ τ > 0, 2*τ ≤ T → ∀ n : ℕ,
    bandCost τ p q (residual s (values Q J d τ) n (fun z => q z*J z)) ≤
      ENNReal.ofReal (M*τ^(1-p/2)) ∧
    bandCost τ p q (scaledSlope Q J s d τ n) ≤ ENNReal.ofReal (M*τ^(1-p/2))

theorem uniform_pair_bounds (A : Elliptic f T) (ht₀ : 0 < T) (hL : 0 ≤ L)
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ {D : V5.Data} (H : V5.Target D), Compatible A H →
      (∀ᵐ t ∂volume.restrict (Ioc 0 D.T), SmoothDate D.a s L t) →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} (P : PriceDensity D.T Q), PriceEquation D.a D.T Q →
        PairBounds D.T p s d M Q P.q (Score.J D P) := by
  obtain ⟨K,hK,hk⟩ := tests (amplitude s)
  obtain ⟨d,M,hd,hM,h⟩ := uniform_true_bands A ht₀ hL hs hp hK
  refine ⟨d,M,hd,hM,?_⟩
  intro D H hc hh Q P hQ τ hτ ht n
  have hu := h H hc hh P hQ
  let G := values Q (Score.J D P) d τ
  have hw := width_pos hd hτ
  have hi := Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc hτ.le ht)
  have he (j : ℕ) : bandCost τ p P.q (stepField s G j) ≤ ENNReal.ofReal (M*τ^(1-p/2)) := by
    refine le_trans (le_of_eq ?_) (hu τ hτ ht _ (relative_range j) _ (hk _ (hw j)).1)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono hi (Fisher.sections H P hQ)] with t hs'
    apply lintegral_congr_ae
    filter_upwards with x
    simp only [V5.scoreCost,G,step_eq hd hτ j s hs'.flux]
  constructor
  · obtain ⟨ns,hns,hl⟩ := subsequence H P hQ hw (width_limit d τ)
    exact series (f := fun z => P.q z*Score.J D P z) hp.le hs.1 P.measurable
      (fun t ht' x => (P.positive t ⟨hτ.trans ht'.1,ht'.2.trans ht⟩ x).le)
      (fun j => (smooth_meas hQ.1 (Score.measurable P) _).1) he hns (ae_mono hi hl) n
  refine le_trans (le_of_eq ?_) (hu τ hτ ht _ (relative_range n) _ (hk _ (hw n)).2)
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [V5.scoreCost,slope_eq]

include H hQ in
theorem pair_bounds (h : SpatialHolder D.T D.a s)
    (hs : s ∈ Ioo (1/2:ℝ) 1) (hp : 1 < p) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ PairBounds D.T p s d M Q P.q (Score.J D P) := by
  obtain ⟨L,hL,hh⟩ := h
  obtain ⟨d,M,hd,hM,hb⟩ := uniform_pair_bounds H.elliptic D.T_pos hL (s := s)
    ⟨by linarith [hs.1],hs.2⟩ hp
  exact ⟨d,M,hd,hM,hb H ⟨rfl,H.elliptic.same⟩ hh P hQ⟩

end Morrey

end
end LSV.Calibration.CIR
