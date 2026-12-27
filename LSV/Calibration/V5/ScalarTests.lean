/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.MixtureScore
import LSV.ScalarMollifiedWeakEquation
import LSV.Interval.BorelScore

/-!
# Recovering scalar score tests from smoothed derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

variable {p s : ℝ}


open LSV.Interval

variable {t : ℝ}

theorem slope_parts (Q : ℝ → ProbabilityMeasure ℝ) (t : ℝ)
    (hδ : 0 < δ) (f : lineTests) :
    (∫ y, slope Q δ (t,y)*f.val y) = -(∫ y, density Q δ (t,y) * LineTest.diff f y) := by
  have hc := scalarScaledBump_smooth δ
  have hk := bump_compact hδ
  have h := Bdd.const 1
  have hu := average_cx Q hc hk h t
  have hv := average_cx Q (contDiff_infty_iff_deriv.mp hc).2 hk.deriv h t
  have hg := LineTest.continuous f
  have hd := LineTest.continuous_diff f
  have ht (x : ℝ) : HasDerivAt f.val (LineTest.diff f x) x :=
    (f.property.1.differentiable (by simp) x).hasDerivAt
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => average_dx Q hc hk h t x) (fun x _ => ht x)
    ((hu.mul hd).integrable_of_hasCompactSupport f.property.2.deriv.mul_left)
    ((hv.mul hg).integrable_of_hasCompactSupport f.property.2.mul_left)
    ((hu.mul hg).integrable_of_hasCompactSupport f.property.2.mul_left)
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

theorem scalar_test_error (Q : ℝ → ProbabilityMeasure ℝ) (t : ℝ) (f : lineTests) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0,
      |(∫ y, density Q δ (t,y) * LineTest.diff f y) -
        ∫ y, LineTest.diff f y ∂(Q t : Measure ℝ)| ≤ C*δ := by
  let g := LineTest.diff f
  have hc : ContDiff ℝ ∞ g := (contDiff_infty_iff_deriv.mp f.property.1).2
  have hg : HasCompactSupport g := f.property.2.deriv
  obtain ⟨C,hC⟩ := hg.deriv.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp hc).2.continuous
  have h₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨C,h₀,?_⟩
  intro δ hδ
  let k := scalarScaledBump δ
  let F (y : ℝ) := ∫ x, k (x-y)*g x
  have hk : Continuous k := (scalarScaledBump_smooth δ).continuous
  have hm : Measurable F :=
    ((hk.comp (continuous_snd.sub continuous_fst)).mul
      (hc.continuous.comp continuous_snd)).measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hi := scalarScaledBump_integrable δ hδ
  have hl (x y : ℝ) : |g x-g y| ≤ C*|x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun a _ => hc.differentiable (by simp) a) (fun _ _ => hC _) (mem_univ y) (mem_univ x)
  have he (y : ℝ) : ‖F y - g y‖ ≤ C*δ := by
    have hu : (∫ x, k (x-y)) = 1 :=
      (integral_sub_right_eq_self k y).trans (scalarScaledBump_mass δ hδ)
    have h₁ : Integrable (fun x => k (x-y) * g x) :=
      ((hk.comp (continuous_id.sub continuous_const)).mul hc.continuous).integrable_of_hasCompactSupport
        hg.mul_left
    have h₂ : Integrable (fun x => k (x-y)) := hi.comp_sub_right y
    have hv : (∫ x, k (x-y)*g y) = g y := by rw [integral_mul_const,hu,one_mul]
    unfold F
    rw [← hv,← integral_sub h₁ (h₂.mul_const _)]
    refine (norm_integral_le_of_norm_le (h₂.mul_const (C*δ)) (ae_of_all _ fun x => ?_)).trans_eq ?_
    · change ‖k (x-y)*g x-k (x-y)*g y‖ ≤ k (x-y)*(C*δ)
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (scalarScaledBump_nonnegative δ hδ _),
        Real.norm_eq_abs]
      rcases le_total |x-y| δ with hh | hh
      · exact mul_le_mul_of_nonneg_left ((hl x y).trans (mul_le_mul_of_nonneg_left hh h₀))
          (scalarScaledBump_nonnegative δ hδ _)
      rw [show k (x-y) = 0 from scalarScaledBump_zero δ hδ _ hh,zero_mul,scalarScaledBump_zero δ hδ _ hh,zero_mul]
    rw [integral_mul_const,hu,one_mul]
  have hi' : Integrable (fun y => F y - g y) (Q t : Measure ℝ) :=
    (integrable_const _).mono' (hm.sub hc.continuous.measurable).aestronglyMeasurable (ae_of_all _ he)
  have hg' : Integrable g (Q t : Measure ℝ) := (LineTest.boundedDiff f).integrable (μ := (Q t : Measure ℝ))
  have hF : Integrable F (Q t : Measure ℝ) :=
    (hi'.fun_add hg').congr (ae_of_all _ fun y => sub_add_cancel _ _)
  have hx := scalarMeasureConvolution_test_duality (Q t) k (fun _ => 1) g hk
    (bump_compact hδ) measurable_const 1 (by simp) hc.continuous hg
  simp only [one_mul] at hx
  change |(∫ y, scalarMeasureConvolution (Q t) k (fun _ => 1) y * g y) -
    ∫ y, g y ∂(Q t : Measure ℝ)| ≤ _
  rw [hx]
  change |(∫ y, F y ∂(Q t : Measure ℝ)) - ∫ y, g y ∂(Q t : Measure ℝ)| ≤ _
  rw [← integral_sub hF hg',← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ he)).trans_eq (by simp)

end
end LSV.Calibration.V5
