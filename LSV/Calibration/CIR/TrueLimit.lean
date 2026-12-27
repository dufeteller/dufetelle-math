/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TrueKernels
import LSV.Calibration.CIR.SignedSmoothing
import LSV.Calibration.CIR.MovingTest

/-!
# Almost everywhere identification of the limit of the smoothed flux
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


include H hQ in
theorem subsequence {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hr : Tendsto ρ atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t ∂times D.T, ∀ᵐ x ∂volume,
      Tendsto (fun n => smoothed Q (Score.J D P) (ρ (ns n)) (t,x)) atTop
        (𝓝 (P.q (t,x)*Score.J D P (t,x))) := by
  let f := Score.J D P
  let u (n : ℕ) := smoothed Q f (ρ n)
  let g := Fisher.exactDensity P f
  have hi := Fisher.flux_integrable H P hQ
  have hf := Score.measurable P
  have he := Fisher.signed_limit_at P hQ.1 hρ hr hf hi
  have ht : TendstoInMeasure (plane D.T) u atTop g := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have h₀ := (ENNReal.continuous_ofReal.tendsto 0).comp he
    rw [ENNReal.ofReal_zero] at h₀
    refine h₀.congr' (Eventually.of_forall fun n => ?_)
    have hu : Integrable (u n - g) (plane D.T) :=
      (Fisher.signed_L1 hQ.1 hf hi (hρ n)).sub ((Fisher.density_transfer P hQ.1 f).1.mp hi)
    change ENNReal.ofReal (∫ z, |(u n - g) z| ∂plane D.T) = eLpNorm (u n - g) 1 (plane D.T)
    rw [eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hu.abs (ae_of_all _ fun z => abs_nonneg _)]
    exact lintegral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [← Real.norm_eq_abs,ofReal_norm])
  obtain ⟨ns,hs,hh⟩ := ht.exists_seq_tendsto_ae
  exact ⟨ns,hs,Measure.ae_ae_of_ae_prod hh⟩

end Morrey

end
end LSV.Calibration.CIR
