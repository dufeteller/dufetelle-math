/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorBands
import LSV.Calibration.CIR.TestProfiles
import LSV.Calibration.CIR.ReferenceFlux

/-!
# Fractional testing of the actual price flux at almost every date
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


theorem match_price (R : Elliptic f T) (h : PriceEquation f T Q) (q : PriceDensity T Q)
    (ht : t ∈ Ioc 0 T) :
    (fun x => scalarParametrixInitialMixture f (Q 0) (t,x)) =ᵐ[volume] fun x => q.q (t,x) := by
  have he := (R.score_density h).signedParametrixMixture R.measurable R.lo R.hi R.positive
    R.bounds R.K R.lip
  have hm := (scalarParametrixInitialMixture_measurable f R.measurable (Q 0)).comp
    (measurable_const (a := t) |>.prodMk measurable_id)
  have he' := (withDensity_eq_iff_of_sigmaFinite
    (q.continuous t ht).measurable.ennreal_ofReal.aemeasurable
    hm.ennreal_ofReal.aemeasurable).mp ((q.law t ht).trans (he _ ht).2.2.2.symm)
  filter_upwards [he',(he _ ht).2.1] with x hx hx'
  simpa only [ENNReal.toReal_ofReal (q.positive t ht x).le,ENNReal.toReal_ofReal hx',
    Function.comp_apply,id_eq] using congrArg ENNReal.toReal hx.symm

include H in
theorem flux_agrees {R : Elliptic f D.T} (h : Section D P t) (ha : ∀ x, f (t,x) = D.a (t,x))
    (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) (x c : ℝ) :
    flux Q R.coeff k c (t,x) = averageLaw Q k (Score.J D P) (t,x)/2/c := by
  have ht := Ioc_subset_Icc_self h.good.1
  have he (l : ℝ → ℝ) : averageLaw Q l R.coeff (t,x) =
      averageLaw Q l H.elliptic.coeff (t,x) := by
    simp only [averageLaw,scalarMeasureConvolution,R.coeff_eq ht,H.elliptic.coeff_eq ht,ha]
  rw [flux,weighted,he,he,Fisher.Section.flux_parts H h hc hk,sub_add_cancel]

/-- Only the horizon and elliptic constants are shared across regularizations. -/
def Compatible (A : Elliptic f T) {D : V5.Data} (H : V5.Target D) : Prop :=
  D.T = T ∧ H.elliptic.lo = A.lo ∧ H.elliptic.hi = A.hi ∧ H.elliptic.K = A.K

theorem uniform_true_bands (A : Elliptic f T) (ht₀ : 0 < T) (hL : 0 ≤ L)
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p) (hK : 0 < K) :
    ∃ d J : ℝ, 0 < d ∧ 0 < J ∧ ∀ {D : V5.Data} (H : V5.Target D), Compatible A H →
      (∀ᵐ t ∂volume.restrict (Ioc 0 D.T), SmoothDate D.a s L t) →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} (P : PriceDensity D.T Q), PriceEquation D.a D.T Q →
      ∀ τ > 0, 2*τ ≤ D.T →
      ∀ e ∈ Ioc (0:ℝ) (1/8), ∀ k, ZeroTest k (d*√τ*e) K →
      (∫⁻ t in Ioc τ (2*τ), payment P.q
        (fun z => averageLaw Q k (Score.J D P) z / 2 / e^s) p t) ≤ ENNReal.ofReal (J*τ^(1-p/2)) := by
  obtain ⟨d,J,hd,hJ,hb⟩ := uniform_bands A ht₀ hL hs hp hK
  refine ⟨d,J,hd,hJ,?_⟩
  intro D H hc h Q P hQ τ hτ ht e he' k hk
  obtain ⟨ht',hl,hu,hk'⟩ := hc
  subst T
  obtain ⟨g,R,hr,hh,he,hm⟩ := uniform_representative H.elliptic hL h
  have ha : A.SameBounds R := ⟨hr.1.trans hl,hr.2.1.trans hu,hr.2.2.trans hk'⟩
  refine le_trans (le_of_eq ?_) (hb R ha hh (hm Q hQ) τ hτ ht e he' k hk)
  refine lintegral_congr_ae ?_
  have hi := Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc hτ.le ht)
  filter_upwards [ae_mono hi he,ae_mono hi (Fisher.sections H P hQ)] with t ha hs'
  apply lintegral_congr_ae
  filter_upwards [match_price R (hm Q hQ) P hs'.good.1] with x hx
  rw [V5.scoreCost,V5.scoreCost,hx,flux_agrees H P (R := R) hs' ha hk.smooth hk.compact]

include H hQ in
theorem true_bands (h : SpatialHolder D.T D.a s)
    (hs : s ∈ Ioo (1/2:ℝ) 1) (hp : 1 < p) (hK : 0 < K) :
    ∃ d J : ℝ, 0 < d ∧ 0 < J ∧ ∀ τ > 0, 2*τ ≤ D.T →
      ∀ e ∈ Ioc (0:ℝ) (1/8), ∀ k, ZeroTest k (d*√τ*e) K →
      (∫⁻ t in Ioc τ (2*τ), payment P.q
        (fun z => averageLaw Q k (Score.J D P) z / 2 / e^s) p t) ≤ ENNReal.ofReal (J*τ^(1-p/2)) := by
  obtain ⟨L,hL,hh⟩ := h
  obtain ⟨d,J,hd,hJ,hb⟩ := uniform_true_bands H.elliptic D.T_pos hL (s := s)
    ⟨by linarith [hs.1],hs.2⟩ hp hK
  exact ⟨d,J,hd,hJ,hb H ⟨rfl,H.elliptic.same⟩ hh P hQ⟩

end Morrey

end
end LSV.Calibration.CIR
