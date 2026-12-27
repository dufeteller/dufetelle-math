/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarResolventTestEquation

/-! The scalar resolvent tests for a separately specified Borel drift. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

/-- Weak scalar Fokker–Planck equation, with independent diffusion and
drift fields. Time is oriented forward from zero. -/
def HasScalarWeakEquationWithDrift (q : ℝ → ProbabilityMeasure ℝ)
    (a b : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t ∈ Icc 0 T,
    (∫ x, f x ∂(q t : Measure ℝ)) = (∫ x, f x ∂(q 0 : Measure ℝ)) +
      ∫ s in 0..t, (∫ x, a (s,x)/2 * deriv (deriv f) x + b (s,x) * deriv f x ∂(q s : Measure ℝ))

/-- The compact-test equation extends to bounded smooth tests with
bounded first and second derivatives for a bounded Borel drift. -/
theorem HasScalarWeakEquationWithDrift.bounded_test
    {q : ℝ → ProbabilityMeasure ℝ} (hq : Continuous q)
    {a b : ℝ × ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) {T A B : ℝ}
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (C : ℝ)
    (hC : ∀ x, |f x| + |deriv f x| + |deriv (deriv f) x| ≤ C) :
    ∀ t ∈ Icc 0 T,
      (∫ x, f x ∂(q t : Measure ℝ)) = (∫ x, f x ∂(q 0 : Measure ℝ)) +
        ∫ s in 0..t, (∫ x, a (s,x)/2 * deriv (deriv f) x + b (s,x) * deriv f x ∂(q s : Measure ℝ)) := by
  intro t ht
  obtain ⟨D,hD,hjet⟩ := scalarCutoffTest_uniform_jets f hf C hC
  let fₙ := fun n => scalarCutoffTest n f
  let G := fun g (w : ℝ × ℝ) => a w / 2 * deriv (deriv g) w.2 + b w * deriv g w.2
  have hm (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : Measurable (G g) := by
    have hg₁ : ContDiff ℝ ∞ (deriv g) := hg.deriv'
    have hg₂ : ContDiff ℝ ∞ (deriv (deriv g)) := hg₁.deriv'
    exact ((ha.div_const 2).mul (hg₂.continuous.measurable.comp measurable_snd)).add
      (hb.mul (hg₁.continuous.measurable.comp measurable_snd))
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) :
      ‖G (fₙ n) (s,x)‖ ≤ (A / 2 + B) * D := by
    obtain ⟨ha',hb'⟩ := hAB s hs x
    have hdp : |deriv (fₙ n) x| ≤ D :=
      le_trans (by linarith [abs_nonneg (fₙ n x),abs_nonneg (deriv (deriv (fₙ n)) x)]) (hjet n x)
    have hddp : |deriv (deriv (fₙ n)) x| ≤ D :=
      le_trans (by linarith [abs_nonneg (fₙ n x),abs_nonneg (deriv (fₙ n) x)]) (hjet n x)
    have hAo := (abs_nonneg _).trans ha'
    have hBo := (abs_nonneg _).trans hb'
    change ‖a (s,x) / 2 * deriv (deriv (fₙ n)) x + b (s,x) * deriv (fₙ n) x‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), add_mul]
    exact add_le_add
      (mul_le_mul (div_le_div_of_nonneg_right ha' (by norm_num)) hddp (abs_nonneg _) (by positivity))
      (mul_le_mul hb' hdp (abs_nonneg _) hBo)
  have hspace (s : ℝ) (hs : s ∈ Icc 0 T) :
      Tendsto (fun n => ∫ x, G (fₙ n) (s,x) ∂(q s : Measure ℝ)) atTop
        (𝓝 (∫ x, G f (s,x) ∂(q s : Measure ℝ))) := by
    refine scalar_probability_bounded_integral_tendsto (q s) (fun n x => G (fₙ n) (s,x))
      (fun x => G f (s,x)) ?_ ((A / 2 + B) * D) (fun n x => hbound n s hs x) ?_
    · intro n
      exact ((hm _ (scalarCutoffTest_smooth_compact n f hf).1).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · intro x
      exact ((scalarCutoffTest_jet_tendsto f x).2.2.const_mul (a (s,x) / 2)).add
        ((scalarCutoffTest_jet_tendsto f x).2.1.const_mul (b (s,x)))
  have htime : Tendsto (fun n => ∫ s in 0..t, (∫ x, G (fₙ n) (s,x) ∂(q s : Measure ℝ))) atTop
      (𝓝 (∫ s in 0..t, (∫ x, G f (s,x) ∂(q s : Measure ℝ)))) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    apply tendsto_integral_of_dominated_convergence (fun _ => (A / 2 + B) * D)
    · intro n
      exact (scalar_narrow_pairing_measurable q hq _ (hm _ (scalarCutoffTest_smooth_compact n f hf).1)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := (q s : Measure ℝ))
          (ae_of_all _ (hbound n s ⟨hs.1.le,hs.2.trans ht.2⟩))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hspace s ⟨hs.1.le,hs.2.trans ht.2⟩
  apply tendsto_nhds_unique (scalarCutoffTest_integral_tendsto (q t) f hf C hC)
  apply ((scalarCutoffTest_integral_tendsto (q 0) f hf C hC).add htime).congr'
  exact .of_forall (fun n => (heq _ (scalarCutoffTest_smooth_compact n f hf).1
    (scalarCutoffTest_smooth_compact n f hf).2 t ht).symm)

/-- The weak equation tested with the resolvent of a compact smooth
function. This is the time evolution before the energy chain rule. -/
theorem HasScalarWeakEquationWithDrift.resolvent_test
    {q : ℝ → ProbabilityMeasure ℝ} (hq : Continuous q)
    {a b : ℝ × ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) {T A B : ℝ}
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∀ t ∈ Icc 0 T,
      (∫ x, scalarResolventPotential (q t) x * φ x) =
        (∫ x, scalarResolventPotential (q 0) x * φ x) +
        ∫ s in 0..t, (∫ x,
          a (s,x)/2 * (scalarResolventTest φ x - φ x) +
          b (s,x) * scalarResolventTest (deriv φ) x ∂(q s : Measure ℝ)) := by
  obtain ⟨C,hC⟩ := scalarResolventTest_bounded_jets φ hφ hk
  intro t ht
  have h := heq.bounded_test hq ha hb hAB _ (scalarResolventTest_smooth φ hφ hk) C hC t ht
  have hi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hk
  rw [scalarResolventTest_duality (q t) φ hφ.continuous hi,
    scalarResolventTest_duality (q 0) φ hφ.continuous hi] at h
  simp_rw [scalarResolventTest_green φ hφ hk, scalarResolventTest_deriv φ hφ hk] at h
  exact h

end LSV
