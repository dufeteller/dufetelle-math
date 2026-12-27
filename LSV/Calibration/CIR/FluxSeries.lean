/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxSection

/-!
# From the uniform spacetime bounds to summable price sections
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
namespace Flux
variable {p s ε H : ℝ} {μ : Measure ℝ} {J U V : ℝ → ℝ} {n j : ℕ}


theorem average_series {f : ℕ → ℝ → ℝ} (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] f n) (hs : Summable (fun n => ∫ t, f n t ∂μ)) :
    (∀ᵐ t ∂μ, Summable (fun n => f n t)) ∧ Integrable (fun t => ∑' n, f n t) μ := by
  have hm (n : ℕ) := (hi n).aestronglyMeasurable.aemeasurable
  have hp := ae_all_iff.mpr hn
  have he : (∫⁻ t, ∑' n, ENNReal.ofReal (f n t) ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n => (hm n).ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (hn n)) hs]
    exact ENNReal.ofReal_lt_top
  have ht : ∀ᵐ t ∂μ, Summable (fun n => f n t) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hm n).ennreal_ofReal) he.ne,hp]
      with t ht hu
    exact (ENNReal.summable_toReal ht.ne).congr fun n => ENNReal.toReal_ofReal (hu n)
  refine ⟨ht,(AEMeasurable.tsum hm).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (hp.mono fun _ h => tsum_nonneg h)).mpr ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) he
  filter_upwards [ht,hp] with t hs hh
  exact ENNReal.ofReal_tsum_of_nonneg hh hs

theorem fee_series {m : ℕ} {T : ℝ} {a : ℕ → ℝ → ℝ} {K : ℝ}
    (hs : 1/2+1/p < s) (ha : ∀ n t, 0 ≤ a n t)
    (hi : ∀ n, IntegrableOn (fun t => t^m*a n t) (Ioc 0 T))
    (hk : ∀ n, (∫ t in Ioc 0 T, t^m*a n t) ≤ K) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), Summable (fun n => fee p s n*a n t)) ∧
    IntegrableOn (fun t => t^m * ∑' n, fee p s n*a n t) (Ioc 0 T) := by
  let f n t := fee p s n * (t^m * a n t)
  have hn (n) : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] f n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (fee_pos _ _ _).le (mul_nonneg (pow_nonneg ht.1.le _) (ha _ _))
  have hsum : Summable (fun n => ∫ t in Ioc 0 T, f n t) := by
    apply ((fees hs).mul_right K).of_nonneg_of_le (fun n => integral_nonneg_of_ae (hn n))
    intro n
    unfold f
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hk n) (fee_pos _ _ _).le
  obtain ⟨hl,hu⟩ := average_series (fun n => (hi n).const_mul _) hn hsum
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,hl] with t ht hh
    have hh' : 0 < t := ht.1
    exact (hh.mul_left (t^m)⁻¹).congr fun n => by field_simp
  refine hu.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← tsum_mul_left]
  exact tsum_congr fun n => mul_left_comm ..

end Flux

end
end LSV.Calibration.CIR
