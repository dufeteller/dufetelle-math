/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorMix
import LSV.Calibration.CIR.TaylorDirac

/-!
# Uniform price-flux estimates on a positive time band
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

variable (H : Elliptic f T) {e : ℝ}

open V5 (start Transitions band slab slab_inner slab_time rate scoreCost measurable_scoreCost bell tail_exponent start_measurable)


def payment (q g : Field) (p t : ℝ) :=
  ∫⁻ y : ℝ, scoreCost p q g (t,y)

include H in
theorem uniform_bands (hT : 0 < T) (hL₀ : 0 ≤ L)
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p) (hK : 0 < K) :
    ∃ d J : ℝ, 0 < d ∧ 0 < J ∧ ∀ {g : Field} (G₀ : Elliptic g T), H.SameBounds G₀ → (∀ t, SmoothDate g s L t) →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation g T Q →
      ∀ τ > 0, 2*τ ≤ T → ∀ e ∈ Ioc (0:ℝ) (1/8), ∀ k, ZeroTest k (d*√τ*e) K →
      (∫⁻ t in Ioc τ (2*τ), payment (scalarParametrixInitialMixture g (Q 0))
        (flux Q G₀.coeff k (e^s)) p t) ≤ ENNReal.ofReal (J*τ^(1-p/2)) := by
  obtain ⟨d,J,hd,hJ,h⟩ := uniform_dirac H hT hL₀ hs hp hK
  refine ⟨d,J,hd,hJ,?_⟩
  intro g G₀ heq₀ hh Q hQ τ hτ ht
  let R := √τ
  have hr : 0 < R := sqrt_pos.mpr hτ
  have hsq : R^2 = τ := sq_sqrt hτ.le
  have hk : R^2/R^p = τ^(1-p/2) := by
    rw [hsq,Real.rpow_sub hτ,Real.rpow_one]
    unfold R
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hτ.le,one_div,inv_mul_eq_div]
  intro e he k hZ
  have h' := h G₀ heq₀ hh R hr (by rwa [hsq]) e he k hZ
  let S := band R ×ˢ (univ : Set ℝ)
  let F := scoreCost p (scalarParametrixInitialMixture g (Q 0)) (flux Q G₀.coeff k (e^s))
  let G (w : Pt) (x : ℝ) := scoreCost p (start g x) (sample G₀ k (e^s) x) w
  have hm : Measurable F := measurable_scoreCost
    (scalarParametrixInitialMixture_measurable g G₀.measurable (Q 0))
    (flux_bdd G₀ hQ.1 hZ.smooth hZ.compact (e^s)).meas
  have hg : Measurable (Function.uncurry G) := by
    have hu := (start_measurable G₀.measurable).comp measurable_swap
    have hd := (sample_meas G₀ hZ.smooth (e^s)).comp measurable_swap
    exact (((continuous_abs.measurable.comp hd).pow_const p).div
      (hu.pow_const (p-1))).ennreal_ofReal
  have heq : (∫⁻ w in S, F w) = ∫⁻ t in Ioc τ (2*τ), payment (scalarParametrixInitialMixture g (Q 0))
      (flux Q G₀.coeff k (e^s)) p t := by
    unfold S band
    erw [setLIntegral_prod F hm.aemeasurable]
    rw [hsq,Measure.restrict_univ,Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rfl
  rw [← heq,← hk]
  have hw : (∫⁻ w in S, F w) ≤ ∫⁻ w in S, ∫⁻ x, G w x ∂(Q 0 : Measure ℝ) := by
    refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono ?_)
    rintro ⟨t,y⟩ hw
    have htt : t ∈ Ioc 0 T := ⟨(sq_pos_of_pos hr).trans_le hw.1.1,
      hw.1.2.trans (by rwa [hsq])⟩
    exact mixture G₀ hQ hZ.smooth hZ.compact hp htt _ y
  rw [lintegral_lintegral_swap (f := G) hg.aemeasurable] at hw
  refine hw.trans ((lintegral_mono (μ := (Q 0 : Measure ℝ)) h').trans_eq ?_)
  rw [lintegral_const,measure_univ,mul_one]

include H in
theorem bands (hT : 0 < T) (hh : ∀ t, SmoothDate f s L t) (hL₀ : 0 ≤ L)
    (hs : s ∈ Ioo (1/2:ℝ) 1) (hp : 1 < p) (hK : 0 < K) :
    ∃ d J : ℝ, 0 < d ∧ 0 < J ∧ ∀ {Q : ℝ → ProbabilityMeasure ℝ}, PriceEquation f T Q →
      ∀ τ > 0, 2*τ ≤ T → ∀ e ∈ Ioc (0:ℝ) (1/8), ∀ k, ZeroTest k (d*√τ*e) K →
      (∫⁻ t in Ioc τ (2*τ), payment (scalarParametrixInitialMixture f (Q 0))
        (flux Q H.coeff k (e^s)) p t) ≤ ENNReal.ofReal (J*τ^(1-p/2)) := by
  obtain ⟨d,J,hd,hJ,h⟩ := uniform_bands H hT hL₀ (s := s) ⟨by linarith [hs.1],hs.2⟩ hp hK
  exact ⟨d,J,hd,hJ,h H ⟨rfl,rfl,rfl⟩ hh⟩

end Morrey

end
end LSV.Calibration.CIR
