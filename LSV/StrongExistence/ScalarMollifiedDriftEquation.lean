/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarMollifiedResolventEvolution
import LSV.StrongExistence.ScalarResolventDriftTests

/-! Spatial smoothing of the scalar forward equation with independent
variance and drift. Both coefficients are averaged against the same law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

/-- Smoothing a signed, bounded coefficient preserves its absolute bound
after division by the smoothed law, with zero used where that law vanishes. -/
theorem scalarMollifiedDrift_bounds_flux
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (b : ℝ → ℝ) (hb : Measurable b)
    (B : ℝ) (hB : ∀ y, |b y| ≤ B) (x : ℝ) :
    |scalarMollifiedVariance n μ b 0 x| ≤ B ∧
      scalarMollifiedVariance n μ b 0 x * scalarMollifiedLaw n μ x =
        scalarMollifiedLawFlux n μ b x := by
  let K := entropyScalarKernel n
  let I := fun y => K (x-y)
  have hB₀ : 0 ≤ B := (abs_nonneg (b 0)).trans (hB 0)
  have hi := scalarMeasureConvolution_slice_integrable μ K b
    (entropyScalarKernel_smooth n).continuous (entropyScalarKernel_compact n) hb B hB x
  have hI : Integrable I (μ : Measure ℝ) := by
    simpa only [I,mul_one] using scalarMeasureConvolution_slice_integrable μ K (fun _ => 1)
      (entropyScalarKernel_smooth n).continuous (entropyScalarKernel_compact n)
      measurable_const 1 (fun _ => by norm_num) x
  have hnorm : |scalarMollifiedLawFlux n μ b x| ≤ B * scalarMollifiedLaw n μ x := by
    change |∫ y, I y * b y ∂(μ : Measure ℝ)| ≤ B * (∫ y, I y * 1 ∂(μ : Measure ℝ))
    simp only [mul_one, ← Real.norm_eq_abs]
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hi.norm (hI.const_mul B) (fun y => by
      rw [norm_mul, Real.norm_eq_abs (I y), abs_of_nonneg (entropyScalarKernel_nonnegative n _),
        Real.norm_eq_abs (b y), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB y) (entropyScalarKernel_nonnegative n _)))
  unfold scalarMollifiedVariance
  split_ifs with hz
  · simp only [hz,mul_zero,abs_zero] at hnorm ⊢
    exact ⟨hB₀,(abs_eq_zero.mp (le_antisymm hnorm (abs_nonneg _))).symm⟩
  · have hpos := lt_of_le_of_ne (scalarMollifiedLaw_nonnegative n μ x) (Ne.symm hz)
    refine ⟨?_,div_mul_cancel₀ _ hz⟩
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr hnorm

/-- Spatial smoothing transports the two generator terms independently.
The resulting probability curve satisfies the same type of weak equation. -/
theorem HasScalarWeakEquationWithDrift.mollify
    {q : ℝ → ProbabilityMeasure ℝ} {a b : ℝ × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    {T amin amax B : ℝ} (hmin : 0 ≤ amin)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc amin amax ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T) (n : ℕ) :
    HasScalarWeakEquationWithDrift (fun t => scalarMollifiedProbability n (q t))
      (fun z => scalarMollifiedVariance n (q z.1) (fun x => a (z.1,x)) amin z.2)
      (fun z => scalarMollifiedVariance n (q z.1) (fun x => b (z.1,x)) 0 z.2) T := by
  intro φ hφ hk t ht
  have density_pair (s : ℝ) (f : ℝ → ℝ) :
      (∫ x, f x ∂(scalarMollifiedProbability n (q s) : Measure ℝ)) =
        ∫ x, scalarMollifiedLaw n (q s) x * f x := by
    rw [← scalarMollifiedProbability_density,integral_withDensity_ofReal _ _
      (scalarMollifiedLaw_smooth n (q s)).continuous.measurable.aemeasurable
      (ae_of_all _ (scalarMollifiedLaw_nonnegative n (q s)))]
  simp only
  rw [density_pair t φ,density_pair 0 φ,
    scalarMollifiedLaw_test_duality n (q t) φ hφ.continuous hk,
    scalarMollifiedLaw_test_duality n (q 0) φ hφ.continuous hk,
    heq _ (entropyScalarMollify_smooth n φ hφ hk) (entropyScalarMollify_compact n φ hk) t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  refine ae_of_all _ (fun s hs => ?_)
  let μ := q s
  let p := scalarMollifiedLaw n μ
  let A := fun x => scalarMollifiedVariance n μ (fun y => a (s,y)) amin x
  let D := fun x => scalarMollifiedVariance n μ (fun y => b (s,y)) 0 x
  let g := entropyScalarMollify n (deriv (deriv φ))
  let h := entropyScalarMollify n (deriv φ)
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
  have hma : Measurable (fun x => a (s,x)) := ha.comp (measurable_const.prodMk measurable_id)
  have hmb : Measurable (fun x => b (s,x)) := hb.comp (measurable_const.prodMk measurable_id)
  have haba (x : ℝ) : |a (s,x)| ≤ amax := by
    rw [abs_of_nonneg (hmin.trans (hAB s hsT x).1.1)]
    exact (hAB s hsT x).1.2
  have habb (x : ℝ) : |b (s,x)| ≤ B := (hAB s hsT x).2
  have hφ₁ : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hφ₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := hφ₁.deriv'
  have haf := scalarMollifiedLawFlux_test_duality n μ (fun x => a (s,x))
    (deriv (deriv φ)) hma amax haba hφ₂.continuous hk.deriv.deriv
  have hbf := scalarMollifiedLawFlux_test_duality n μ (fun x => b (s,x))
    (deriv φ) hmb B habb hφ₁.continuous hk.deriv
  have hA (x : ℝ) : A x * p x = scalarMollifiedLawFlux n μ (fun y => a (s,y)) x :=
    scalarMollifiedVariance_flux n μ _ hma amin amax hmin (fun y => (hAB s hsT y).1) x
  have hD (x : ℝ) : D x * p x = scalarMollifiedLawFlux n μ (fun y => b (s,y)) x :=
    (scalarMollifiedDrift_bounds_flux n μ _ hmb B habb x).2
  have hbD (x : ℝ) : |D x| ≤ B :=
    (scalarMollifiedDrift_bounds_flux n μ _ hmb B habb x).1
  have haD (x : ℝ) : |A x| ≤ amax := by
    have hh := scalarMollifiedVariance_bounds n μ _ hma amin amax hmin
      (fun y => (hAB s hsT y).1) x
    rw [abs_of_nonneg (hmin.trans hh.1)]
    exact hh.2
  have hi (c f : ℝ → ℝ) (m : Measurable c) (hf : ContDiff ℝ ∞ f)
      (hkf : HasCompactSupport f) (C : ℝ) (hc : ∀ x, |c x| ≤ C) :
      Integrable (fun x => c x * entropyScalarMollify n f x) (μ : Measure ℝ) := by
    have hcont := (entropyScalarMollify_smooth n f hf hkf).continuous
    obtain ⟨K,hK⟩ := hcont.bounded_above_of_compact_support (entropyScalarMollify_compact n f hkf)
    refine (integrable_const (C*K)).mono' (m.mul hcont.measurable).aestronglyMeasurable
      (ae_of_all _ (fun x => ?_))
    rw [norm_mul,Real.norm_eq_abs (c x)]
    exact mul_le_mul (hc x) (hK x) (norm_nonneg _) ((abs_nonneg _).trans (hc 0))
  have hg := hi _ _ hma hφ₂ hk.deriv.deriv amax haba
  have hh := hi _ _ hmb hφ₁ hk.deriv B habb
  have hright (c f : ℝ → ℝ) (m : Measurable c) (hf : Continuous f)
      (hkf : HasCompactSupport f) (C : ℝ) (hc : ∀ x, |c x| ≤ C) :
      Integrable (fun x => p x * (c x * f x)) := by
    obtain ⟨K,hK⟩ := hf.bounded_above_of_compact_support hkf
    exact (scalarMollifiedLaw_integrable_mass n μ).1.mul_bdd
      (m.mul hf.measurable).aestronglyMeasurable (ae_of_all _ (fun x => by
        change ‖c x*f x‖ ≤ C*K
        rw [norm_mul,Real.norm_eq_abs (c x)]
        exact mul_le_mul (hc x) (hK x) (norm_nonneg _) ((abs_nonneg _).trans (hc 0))))
  have hAm : Measurable A := (scalarMollifiedVariance_joint_measurable (fun _ => μ)
    continuous_const (fun z => a (s,z.2)) (hma.comp measurable_snd) n amin).comp
      ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)
  have hDm : Measurable D := (scalarMollifiedVariance_joint_measurable (fun _ => μ)
    continuous_const (fun z => b (s,z.2)) (hmb.comp measurable_snd) n 0).comp
      ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)
  have hiA := hright A _ hAm hφ₂.continuous hk.deriv.deriv amax haD
  have hiD := hright D _ hDm hφ₁.continuous hk.deriv B hbD
  rw [entropyScalarMollify_test_second_deriv n φ hφ hk,entropyScalarMollify_test_deriv n φ hφ hk,
    density_pair]
  change (∫ x, a (s,x)/2*g x + b (s,x)*h x ∂(μ : Measure ℝ)) =
    ∫ x, p x*(A x/2*deriv (deriv φ) x + D x*deriv φ x)
  calc
    _ = (∫ x, a (s,x)*g x ∂(μ : Measure ℝ))/2 +
        (∫ x, b (s,x)*h x ∂(μ : Measure ℝ)) := by
      rw [← integral_div,← integral_add (hg.div_const 2) hh]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by ring)
    _ = (∫ x, p x*(A x*deriv (deriv φ) x))/2 + (∫ x, p x*(D x*deriv φ x)) := by
      rw [← haf,← hbf]
      simp_rw [← hA,← hD]
      have ha' (x : ℝ) : A x*p x*deriv (deriv φ) x = p x*(A x*deriv (deriv φ) x) := by ring
      have hb' (x : ℝ) : D x*p x*deriv φ x = p x*(D x*deriv φ x) := by ring
      simp_rw [ha',hb']
    _ = _ := by
      rw [← integral_div,← integral_add (hiA.div_const 2) hiD]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by ring)

end LSV
