/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarEulerPositiveGaussianDensity

/-! Compact-strip Gaussian mixture bounds for arbitrary probability inputs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

namespace LSV

/-- A Gaussian mixture has a global upper bound and a compact lower
bound on each strip separated from the initial time. -/
theorem HasPositiveGaussianMixtureCurve.local_density_bounds
    {T : ℝ} (hT : 0 < T) {a : ℝ × ℝ → ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
    (hmix : HasPositiveGaussianMixtureCurve Q a T) :
    let q := fun w => ENNReal.ofReal (scalarParametrixInitialMixture a (Q 0) w)
    (∀ δ > 0, ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ t ∈ Icc δ T, ∀ x, q (t,x) ≤ b) ∧
    (∀ δ > 0, ∀ R > 0, ∃ k : ℝ≥0∞, 0 < k ∧
      ∀ t ∈ Icc δ T, ∀ x ∈ Icc (-R) R, k ≤ q (t,x)) := by
  intro q
  constructor
  · intro δ hδ
    obtain ⟨_, _, B, V, _, _, hB, hV, hbounds⟩ := hmix.2.2.2
    refine ⟨ENNReal.ofReal (B * gaussianHeatKernel (V * δ) 0), ENNReal.ofReal_ne_top, ?_⟩
    intro t ht x
    have ht₀ := hδ.trans_le ht.1
    have hcenter : gaussianHeatKernel (V * t) 0 ≤ gaussianHeatKernel (V * δ) 0 := by
      have h₀ : 0 < Real.sqrt (2 * Real.pi * (V * δ)) := by positivity
      have h₁ : Real.sqrt (2 * Real.pi * (V * δ)) ≤ Real.sqrt (2 * Real.pi * (V * t)) :=
        Real.sqrt_le_sqrt (by gcongr; exact ht.1)
      simpa only [gaussianHeatKernel, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero,
        zero_div, Real.exp_zero, mul_one] using inv_anti₀ h₀ h₁
    have hi := gaussianHeatKernel_probability_integrable (Q 0) (V * t) x (mul_pos hV ht₀)
    have hle : (∫ y, gaussianHeatKernel (V * t) (y - x) ∂(Q 0 : Measure ℝ)) ≤
        gaussianHeatKernel (V * δ) 0 := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono hi (integrable_const (gaussianHeatKernel (V * δ) 0))
          (fun y => (gaussianHeatKernel_le_center _ _ (mul_pos hV ht₀)).trans hcenter)
    exact ENNReal.ofReal_le_ofReal (((hbounds t ⟨ht₀, ht.2⟩ x).2).trans
      (mul_le_mul_of_nonneg_left hle hB))
  · intro δ hδ R hR
    obtain ⟨c, C, _, _, hc, hC, _, _, hbounds⟩ := hmix.2.2.2
    let m : Measure ℝ := Q 0
    obtain ⟨n, hn⟩ := exists_pos_ball (μ := m) (0 : ℝ) (by intro he; simpa [he] using (measure_univ (μ := m)))
    let K := Metric.ball (0 : ℝ) n
    let e := Real.exp (-C * ((n : ℝ) + R)^2 / δ)
    have hm : 0 < m.real K := ENNReal.toReal_pos (ne_of_gt hn) (measure_ne_top _ _)
    have he : 0 < e := Real.exp_pos _
    refine ⟨ENNReal.ofReal (c / Real.sqrt T * (m.real K * e)),
      ENNReal.ofReal_pos.mpr (mul_pos (div_pos hc (Real.sqrt_pos.mpr hT)) (mul_pos hm he)), ?_⟩
    intro t ht x hx
    have ht₀ := hδ.trans_le ht.1
    let g := fun y : ℝ => Real.exp (-C * |y - x|^2 / t)
    have hg : Integrable g m := gaussianExponential_probability_integrable (Q 0) t C x ht₀ hC.le
    have hKg : ∀ y ∈ K, e ≤ g y := by
      intro y hy
      have hy' : |y| < (n : ℝ) := by simpa [K, Metric.mem_ball, Real.dist_eq] using hy
      have hxy : |y - x| ≤ (n : ℝ) + R :=
        (abs_sub _ _).trans (add_le_add hy'.le (abs_le.mpr hx))
      change Real.exp _ ≤ Real.exp _
      apply Real.exp_le_exp.mpr
      have hnum : C * |y - x|^2 ≤ C * ((n : ℝ) + R)^2 := by gcongr
      have hdiv := (div_le_div_of_nonneg_right hnum ht₀.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hC.le (sq_nonneg _)) hδ ht.1)
      simpa only [neg_mul, neg_div] using neg_le_neg hdiv
    have hKint : m.real K * e ≤ ∫ y, g y ∂m := by
      calc
        m.real K * e = ∫ _ in K, e ∂m := by rw [setIntegral_const]; rfl
        _ ≤ ∫ y in K, g y ∂m :=
          setIntegral_mono_on ((integrable_const e).integrableOn) hg.integrableOn Metric.isOpen_ball.measurableSet hKg
        _ ≤ _ := setIntegral_le_integral hg (ae_of_all _ fun _ => Real.exp_nonneg _)
    have hroot : c / Real.sqrt T ≤ c / Real.sqrt t :=
      div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt ht.2)
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul hroot hKint (mul_nonneg hm.le he.le) (by positivity)).trans
        (hbounds t ⟨ht₀, ht.2⟩ x).1)

/-- The original H1 assumptions identify the positive mixture for a
specified scalar score curve. This uses the initial law of that curve. -/
theorem OriginalLSVCoefficientValues.gaussian_mixture_of_score_curve
    (d : OriginalLSVCoefficientValues) (Q : ℝ → ProbabilityMeasure ℝ)
    (hscore : HasScalarScoreDensityCurve Q d.a d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ w ∂volume.restrict {w : ℝ × ℝ | w.1 ∈ Icc 0 d.T}, |D w| + |DD w| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x))) :
    ∃ L : ℝ≥0, ∃ rep : ScalarLipschitzRepresentative d.a d.T d.amin d.amax L,
      HasPositiveGaussianMixtureCurve Q rep.coefficient d.T := by
  obtain ⟨L, ⟨rep⟩⟩ := original_scalar_exists_lipschitz_representative
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD
    d.a_measurable hD hDD d.a_bounds hb hsec hc
  have hScore := hscore.lipschitzRepresentative rep
  have hm := hScore.signedParametrixMixture rep.measurable d.amin d.amax d.amin_pos
    (fun s _ x => rep.bounds s x) L (fun s _ => rep.lipschitz s)
  have hk := d.scalar_representative_positive_gaussian_kernel D DD K hK hD hDD hb hsec hc L rep
  exact ⟨L, rep, hk.initialMixture rep.measurable Q hm⟩

/-- Densities of the same scalar marginals inherit uniform bounds from
one mixture. The bound is common to the entire sequence regardless of
the choice of representatives. -/
theorem HasPositiveGaussianMixtureCurve.bounds_for_common_densities
    {T : ℝ} (hT : 0 < T) {a : ℝ × ℝ → ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
    (hmix : HasPositiveGaussianMixtureCurve Q a T)
    (q : ℕ → ℝ × ℝ → ℝ≥0∞) (hq : ∀ n, Measurable (q n))
    (hMarg : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      volume.withDensity (fun x => q n (t,x)) = (Q t : Measure ℝ))
    (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ c b : ℝ≥0∞, 0 < c ∧ b ≠ ⊤ ∧
      ∀ᵐ t ∂volume.restrict (Ioc δ T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
        ∀ n, c ≤ q n (t,x) ∧ q n (t,x) ≤ b := by
  let f := scalarParametrixInitialMixture a (Q 0)
  obtain ⟨hUpper,hLower⟩ := hmix.local_density_bounds hT
  obtain ⟨b,hb,hbU⟩ := hUpper δ hδ
  obtain ⟨c,hc,hcL⟩ := hLower δ hδ R hR
  refine ⟨c,b,hc,hb,?_⟩
  have hsub : Ioc δ T ⊆ Ioc (0 : ℝ) T := fun _ h => ⟨hδ.trans h.1,h.2⟩
  have hQ : ∀ᵐ t ∂volume.restrict (Ioc δ T), ∀ n,
      volume.withDensity (fun x => q n (t,x)) = (Q t : Measure ℝ) :=
    ae_all_iff.2 (fun n => ae_restrict_of_ae_restrict_of_subset hsub (hMarg n))
  filter_upwards [hQ,ae_restrict_mem measurableSet_Ioc] with t he ht
  have hmixLaw := (hmix.2.2.1 t (hsub ht)).2.2.2
  have hsame (n : ℕ) : ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      q n (t,x) = ENNReal.ofReal (f (t,x)) := by
    apply ae_restrict_of_ae
    apply (withDensity_eq_iff_of_sigmaFinite
      ((hq n).comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((hmix.1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable)).mp
    exact (he n).trans hmixLaw.symm
  filter_upwards [ae_all_iff.2 hsame, ae_restrict_mem measurableSet_Icc] with x hx hxR n
  rw [hx n]
  exact ⟨hcL t ⟨ht.1.le,ht.2⟩ x hxR,hbU t ⟨ht.1.le,ht.2⟩ x⟩

end LSV
