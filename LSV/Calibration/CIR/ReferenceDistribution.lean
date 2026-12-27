/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceTestLimit

/-!
# Reconstructing the scalar time score from the plane integral identity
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

variable (q : PriceDensity T Q) {t : ℝ}

open V5 (mesh mesh_pos mesh_limit)
variable {b : Field}


def WeightedTest (T : ℝ) (q : PriceDensity T Q) (B : Field) : Prop :=
  ∀ (φ : scalarCompactTests) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
    tsupport θ ⊆ Ioo 0 T →
    Integrable (fun z => q.q z * (B z * tensor φ θ z)) (plane T) ∧
    (∫ z, q.q z * (B z * tensor φ θ z) ∂plane T) =
      -(∫ z, q.q z * tensor φ (deriv θ) z ∂plane T)

theorem weighted_time_score (hQ : Continuous Q) {B : Field} (hm : Measurable B)
    (hi : Integrable (fun z => q.q z*(z.1^2 * B z^2)) (plane T))
    (hw : WeightedTest T q B) : Score.TimeScore T Q B := by
  have hh := (density_transfer q hQ (fun z => z.1^2 * B z^2)).1.mpr hi
  obtain ⟨hl,hg⟩ := (Measure.integrable_compProd_iff hh.aestronglyMeasurable).mp hh
  refine ⟨hm,?_,?_,?_⟩
  · filter_upwards [hl,ae_restrict_mem measurableSet_Ioc] with t ht hs
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (sq_pos_of_pos hs.1).ne') _).mp ht
  · exact hg.congr (ae_of_all _ fun t => by
      change (∫ x, ‖t^2 * B (t,x)^2‖ ∂(Q t : Measure ℝ)) = _
      simp only [Score.square,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        integral_const_mul])
  intro φ θ hc hk hs
  obtain ⟨ha,hb⟩ := hw φ θ hc hk hs
  have hd := (contDiff_infty_iff_deriv.mp hc).2.continuous
  have hu := (density_transfer q hQ (fun z => B z * tensor φ θ z)).1.mpr ha
  have hv : Integrable (tensor φ (deriv θ)) (occupation T Q hQ) :=
    (tensor_bdd φ hd hk.deriv).integrable measurable_id
  rw [← (density_transfer q hQ _).2,← (density_transfer q hQ _).2,occupation,
    Measure.integral_compProd hu,Measure.integral_compProd hv] at hb
  have he (f u : ℝ → ℝ) (h : tsupport u ⊆ Ioo 0 T) :
      (∫ s, f s*u s) = ∫ s, f s*u s ∂times T :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hh => ht (Ioo_subset_Ioc_self (h hh))))).symm
  rw [he _ _ hs,he _ _ (tsupport_deriv_subset.trans hs)]
  refine Eq.trans ?_ (hb.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards with t
    change Score.pair Q B φ t * θ t = ∫ x, B (t,x) * tensor φ θ (t,x) ∂(Q t : Measure ℝ)
    rw [Score.pair,← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by unfold tensor; ring
  apply integral_congr_ae
  filter_upwards with t
  change (∫ x, deriv θ t * φ x ∂(Q t : Measure ℝ)) = Score.priceTest Q φ t * deriv θ t
  rw [integral_const_mul,mul_comm,Score.priceTest]

end Fisher

end
end LSV.Calibration.CIR
