/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TaylorTranslationL1
import LSV.PlanarAdjointGaussianTaylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- The source Taylor remainder after translation, retaining the real
Fréchet derivatives rather than postulating an adjoint expansion. -/
def planarTaylorTranslationRemainder (f : (ℝ × ℝ) → ℝ)
    (v x : ℝ × ℝ) : ℝ :=
  f (x+v)-f x-fderiv ℝ f x v-planarSecondDifferential f x v v/2

theorem planarTaylorTranslationRemainder_integral (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiff ℝ 3 f) (v x : ℝ × ℝ) :
    planarTaylorTranslationRemainder f v x =
      (∫u in (0:ℝ)..1, (1-u)^2 *
        iteratedFDeriv ℝ 3 f (x+u • v) (fun _ => v))/2 := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f:=f) (x:=x) (y:=v) (n:=2) (fun _ _ => hf.contDiffAt)
  norm_num [Finset.sum_range_succ, iteratedFDeriv_two_apply,
    planarSecondDifferential, smul_eq_mul] at ht
  unfold planarTaylorTranslationRemainder planarSecondDifferential
  linarith

/-- The planar bound with the exact integrated Taylor weight. -/
theorem planarTaylorTranslationRemainder_L1_one_sixth (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiff ℝ 3 f) (hi : Integrable (iteratedFDeriv ℝ 3 f) volume)
    (v : ℝ × ℝ) :
    Integrable (planarTaylorTranslationRemainder f v) volume ∧
    (∫x, |planarTaylorTranslationRemainder f v x|) ≤
      ‖v‖^3/6 * ∫x, ‖iteratedFDeriv ℝ 3 f x‖ := by
  exact translationTaylorRemainder_L1 (ν := (volume : Measure (ℝ × ℝ))) f hf hi v

/-- The historical planar Taylor estimate. -/
theorem planarTaylorTranslationRemainder_L1 (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiff ℝ 3 f) (hi : Integrable (iteratedFDeriv ℝ 3 f) volume)
    (v : ℝ × ℝ) :
    Integrable (planarTaylorTranslationRemainder f v) volume ∧
    (∫x, |planarTaylorTranslationRemainder f v x|) ≤
      ‖v‖^3/2 * ∫x, ‖iteratedFDeriv ℝ 3 f x‖ := by
  obtain ⟨hR, h⟩ := planarTaylorTranslationRemainder_L1_one_sixth f hf hi v
  refine ⟨hR, h.trans ?_⟩
  apply mul_le_mul_of_nonneg_right
  · have ht : 0 ≤ ‖v‖ ^ 3 := by positivity
    linarith
  · exact integral_nonneg fun _ => norm_nonneg _

/-- For the real Gaussian source profile, compact support of the source
weight supplies the integrability of its third derivative. Thus even
that integrability is not added as a premise to the Gaussian statement.
Uniform integration of the displayed budget in `z` is a separate task. -/
theorem planarAdjointGaussianSource_remainder_L1
    (ρ mx my a b c : (ℝ × ℝ) → ℝ)
    (hρ : ContDiff ℝ 3 ρ) (hρc : HasCompactSupport ρ)
    (hmx : ContDiff ℝ 3 mx) (hmy : ContDiff ℝ 3 my)
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (hc : ContDiff ℝ 3 c)
    (ha0 : ∀ x, a x ≠ 0) (hc0 : ∀ x, c x ≠ 0) (r : ℝ) (z : ℝ × ℝ) :
    Integrable (fun y => planarAdjointSourceRemainder
      (planarAdjointGaussianSource ρ mx my a b c) r y z) volume ∧
    (∫y, |planarAdjointSourceRemainder (planarAdjointGaussianSource ρ mx my a b c) r y z|) ≤
      |r|^3*‖z‖^3/2 * ∫x,
        ‖iteratedFDeriv ℝ 3 (fun w => planarAdjointGaussianSource ρ mx my a b c w z) x‖ := by
  let f : (ℝ × ℝ) → ℝ := fun x => planarAdjointGaussianSource ρ mx my a b c x z
  have hf : ContDiff ℝ 3 f :=
    planarAdjointGaussianSource_contDiff ρ mx my a b c hρ hmx hmy ha hb hc ha0 hc0 z
  have hfc : HasCompactSupport f := planarAdjointGaussianSource_hasCompactSupport _ _ _ _ _ _ hρc z
  have hi : Integrable (iteratedFDeriv ℝ 3 f) volume :=
    (hf.continuous_iteratedFDeriv (m:=3) (by norm_num)).integrable_of_hasCompactSupport
      (hfc.iteratedFDeriv 3)
  have h := planarTaylorTranslationRemainder_L1 f hf hi (-r • z)
  have he (y : ℝ × ℝ) : planarTaylorTranslationRemainder f (-r • z) y =
      planarAdjointSourceRemainder (planarAdjointGaussianSource ρ mx my a b c) r y z := by
    simp only [planarTaylorTranslationRemainder, planarAdjointSourceRemainder,
      planarSecondDifferential, map_smul, smul_apply, smul_eq_mul, neg_smul,
      map_neg, neg_apply, ←sub_eq_add_neg]
    dsimp only [f]
    ring
  rw [show planarTaylorTranslationRemainder f (-r • z) =
    (fun y => planarAdjointSourceRemainder (planarAdjointGaussianSource ρ mx my a b c) r y z)
      from funext he] at h
  simpa only [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow] using h

end
end LSV
