/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.CalibratedLaws
import LSV.Heston.CIR.UniformMoments
import LSV.Heston.CIR.RegularizationDefect
import LSV.Heston.CIR.InverseMomentSmoothing
import LSV.Heston.Estimates.PeriodicMomentTransfer
import LSV.Heston.Estimates.EntropySourceAlgebra
import LSV.Heston.Estimates.EntropyPairings
import LSV.Classical.ActualJMomentBound
import LSV.Classical.OriginalUniformHBudgets
import LSV.OriginalConstructedScalarScores

/-! Estimates along the actual inner periodic subsequences. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction ContDiff
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private theorem fixed_torus_moment_tail
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    {ι : Type*} (time : ι → Icc (0:ℝ) A.T)
    (r M : ℝ) (hb : ∀ t : ι,
      (∫ z, Real.exp (r*z.2) ∂(G.curve.law (time t) : Measure (ℝ × ℝ))) ≤ M) :
    let Q := G.curve
    let d := regularized_coefficients A P n
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t : ι,
      let L := d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num)
        (clippedInitialLaw μ n) (Q.subsequence j) (time t)
      Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)) (L : Measure (ℝ × ℝ)) ∧
      (∫ z : ℝ × ℝ, Real.exp (r*z.2) ∂(L : Measure (ℝ × ℝ))) ≤ M+1 := by
  intro Q d
  let I := initial_log_approximation μ hpos
  have hi := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at hi
  have hi₀ : Integrable (fun z : ℝ×ℝ => Real.exp (2*1*z.2^2))
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by simpa only [mul_one] using hi
  obtain ⟨κ,B,hκ,hB,hbudget⟩ :=
    actual_centered_periodic_gaussian Q (by norm_num) hi₀
  let a := fun j (t : ι) =>
    d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) (Q.subsequence j) (time t)
  let b := fun t : ι => Q.law (time t)
  have hgauss (t : ι) :
      Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (b t : Measure (ℝ×ℝ)) ∧
      (∫ z, Real.exp (κ*z.2^2) ∂(b t : Measure (ℝ×ℝ))) ≤ B := by
    have hc : Tendsto (fun j => a j t) atTop (𝓝 (b t)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
        (fun f => (Q.law_limit f).tendsto_at (time t))
    exact probability_continuous_nonnegative_moment_bound (b t) _ hc
      (fun z : ℝ×ℝ => Real.exp (κ*z.2^2)) (by fun_prop) (fun _ => (Real.exp_pos _).le) B hB
      (fun j => hbudget j (time t))
  obtain ⟨j₀,hj⟩ := uniform_exponential_moment_transfer a b r κ B M hκ hB
    (fun j t => (hbudget j (time t)).1) (fun t => (hgauss t).1)
    (fun j t => (hbudget j (time t)).2) (fun t => (hgauss t).2)
    hb (fun f => (Q.law_limit f).comp time)
  refine ⟨j₀, fun j h jtime => ⟨?_, hj j h jtime⟩⟩
  exact ((gaussian_exp_L2 (a j jtime : Measure (ℝ×ℝ)) r κ B hκ
    (hbudget j (time jtime)).1 (hbudget j (time jtime)).2).1).integrable (by norm_num)

/-- Uniform physical exponential moments on a tail of each selected inner
sequence. The threshold may depend on the outer index and exponent. -/
theorem cir_torus_exponential_moment_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (r : ℝ) (hr : -P.nu < r) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t : Icc (0 : ℝ) A.T,
        let L := d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num)
          (clippedInitialLaw μ n) (Q.subsequence j) t
        Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)) (L : Measure (ℝ × ℝ)) ∧
        (∫ z : ℝ × ℝ, Real.exp (r*z.2) ∂(L : Measure (ℝ × ℝ))) ≤ B := by
  intro G
  have hm : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 A.T,
      (∫ z, Real.exp (r*z.2) ∂((G n).curve.law t : Measure (ℝ×ℝ))) ≤ M := by
    obtain hrneg | rfl | hrpos := lt_trichotomy r 0
    · obtain ⟨M,hM,h⟩ := (cir_uniform_moments A P μ hpos hprice hpositive hinverse).2
        (-r) (by linarith) (by linarith)
      refine ⟨M,hM,fun n t ht => ?_⟩
      simpa only [neg_neg] using (h n t ht).2
    · refine ⟨1,by norm_num,?_⟩
      intro n t ht
      simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, le_refl]
    · obtain ⟨M,hM,h⟩ := (cir_uniform_moments A P μ hpos hprice hpositive hinverse).1 r hrpos
      exact ⟨M,hM,fun n t ht => (h n t ht).2⟩
  obtain ⟨M,hM,h⟩ := hm
  exact ⟨M+1, add_nonneg hM zero_le_one, fun n => fixed_torus_moment_tail (G n) hpos id r M
    (fun t => h n t t.2)⟩


/-- The selected periodic laws inherit the positive-time inverse-moment
bounds independently of the outer cutoff index. -/
theorem cir_torus_inverse_moment_tails_after
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (p : ℝ) (hp : 0 < p) (hpν : p < P.nu) (δ : ℝ) (hδ : 0 < δ) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t : Icc (0 : ℝ) A.T, δ ≤ (t:ℝ) →
        let L := d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num)
          (clippedInitialLaw μ n) (Q.subsequence j) t
        Integrable (fun z : ℝ × ℝ => Real.exp (-p*z.2)) (L : Measure (ℝ × ℝ)) ∧
        (∫ z, Real.exp (-p*z.2) ∂(L : Measure (ℝ × ℝ))) ≤ B := by
  intro G
  obtain ⟨B,hB,h⟩ := cir_inverse_moment_uniform_after A P μ hpos hprice p hp hpν δ hδ
  refine ⟨B+1, add_nonneg hB zero_le_one, ?_⟩
  intro n Q d
  let time : {t : Icc (0:ℝ) A.T // δ ≤ (t:ℝ)} → Icc (0:ℝ) A.T := Subtype.val
  obtain ⟨j₀,hj⟩ := fixed_torus_moment_tail (G n) hpos time (-p) B
    (fun t => (h n t.1 t.2 t.1.2.2).2)
  exact ⟨j₀, fun j hj₀ t ht => hj j hj₀ ⟨t,ht⟩⟩

/-- The actual periodised log variance lies in the interval obtained by
shifting the factor coordinate over the support of the mollifier and by
including the value zero used outside the time interval. -/
theorem cir_periodic_log_variance_bounds
    (A : LocalVariance) (P : CIRParameters) (n k : ℕ) (t x z : ℝ)
    (hx : |x| ≤ driftTorusRadius k) (hz : |z| ≤ driftTorusRadius k) :
    let d := regularized_coefficients A P n
    let l := originalLogVarianceApproximation A.T k d.ell (t,(x,z))
    min 0 (z-1) ≤ l ∧ l ≤ max 0 (z+1) := by
  intro d l
  let L := min 0 (z-1)
  let U := max 0 (z+1)
  have hL : L ≤ 0 := min_le_left _ _
  have hU : 0 ≤ U := le_max_left _ _
  let f := extendedSpaceTimeCoefficient A.T d.ell
  let F := fun u : CoefficientSpace => f ((t,(x,z))-u)
  let σ := coefficientSpaceKernelMeasure k
  have hm : Measurable f := extendedSpaceTimeCoefficient_measurable A.T d.ell d.ell_measurable
  have hF : Measurable F :=
    hm.comp (show Measurable (fun u : CoefficientSpace => (t,(x,z))-u) by fun_prop)
  have hg : ∀ᵐ u ∂σ, L ≤ F u ∧ F u ≤ U := by
    filter_upwards [coefficientSpaceKernelMeasure_support k] with u hu
    change |u.2.2| ≤ 1 at hu
    have hu' := abs_le.mp hu
    change L ≤ extendedSpaceTimeCoefficient A.T d.ell
      (t-u.1,(x-u.2.1,z-u.2.2)) ∧
      extendedSpaceTimeCoefficient A.T d.ell (t-u.1,(x-u.2.1,z-u.2.2)) ≤ U
    by_cases ht : t-u.1 ∈ Icc 0 A.T
    · simp only [extendedSpaceTimeCoefficient, ite_eq_left ht]
      change L ≤ z-u.2.2 ∧ z-u.2.2 ≤ U
      exact ⟨(min_le_right _ _).trans (by linarith), (by linarith : z-u.2.2 ≤ z+1).trans
        (le_max_right _ _)⟩
    · simpa only [extendedSpaceTimeCoefficient, ite_eq_right ht] using And.intro hL hU
  have hi : Integrable F σ := by
    refine (integrable_const (U-L)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [hg] with u hu
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let m := ∫ u, F u ∂σ
  have hml : L ≤ m := by
    have h := integral_mono_ae (integrable_const L) hi (hg.mono (fun _ h => h.1))
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hmu : m ≤ U := by
    have h := integral_mono_ae hi (integrable_const U) (hg.mono (fun _ h => h.2))
    simpa only [integral_const,probReal_univ,one_smul] using h
  let c := coefficientFactorCutoff k x * coefficientFactorCutoff k z
  have hc : 0 ≤ c := mul_nonneg (coefficientFactorCutoff k).nonneg (coefficientFactorCutoff k).nonneg
  have hc₁ : c ≤ 1 := by
    simpa only [one_mul] using mul_le_mul
      ((coefficientFactorCutoff k).le_one (x := x)) ((coefficientFactorCutoff k).le_one (x := z))
      ((coefficientFactorCutoff k).nonneg (x := z)) (zero_le_one : (0 : ℝ) ≤ 1)
  have hl : l = c*m := by
    unfold l originalLogVarianceApproximation
    rw [periodicSpaceTimeCoefficient_centered_value _ _ _ hx hz, coefficientSpaceMollify_average]
  rw [hl]
  exact ⟨(by nlinarith only [mul_nonneg (sub_nonneg.mpr hc₁) (neg_nonneg.mpr hL)] :
      L ≤ c*L).trans (mul_le_mul_of_nonneg_left hml hc),
    (mul_le_mul_of_nonneg_left hmu hc).trans (mul_le_of_le_one_left hU hc₁)⟩

/-- Preserving the positive floor through the true diffusion convolution and
periodisation gives a common bound for its reciprocal square. -/
theorem cir_periodic_inverse_variance_bound
    (A : LocalVariance) (P : CIRParameters) (n k : ℕ) (t z : ℝ)
    (hz : |z| ≤ driftTorusRadius k) :
    let d := regularized_coefficients A P n
    let η := originalDiffusionApproximation A.T d.etaMax k d.eta (t,z)
    0 < η ∧ η⁻¹ ^ (2 : ℕ) ≤ (Real.exp (z+1) + epsilon n) / P.xi^2 := by
  intro d η
  let f := extendedFactorDiffusion A.T d.etaMax d.eta
  let e := epsilon n
  let B := P.xi / Real.sqrt (Real.exp (z+1) + e)
  have he := epsilon_pos n
  have hξ := P.xi_pos
  have hB : 0 < B := div_pos hξ (Real.sqrt_pos.mpr (add_pos (Real.exp_pos _) he))
  have hm : Measurable f := extendedFactorDiffusion_measurable A.T d.etaMax d.eta d.eta_measurable
  have hf : ∀ w, 0 < f w ∧ f w ≤ d.etaMax :=
    extendedFactorDiffusion_bounds A.T d.etaMax d.etaMax_pos d.eta fun u hu y =>
      d.eta_bounds u hu y
  have hlow : ∀ᵐ u ∂coefficientKernelMeasure k, B ≤ f (t-u.1,z-u.2) := by
    filter_upwards [coefficientKernelMeasure_factor_support k] with u hu
    have hsup := abs_le.mp hu
    by_cases ht : t-u.1 ∈ Icc 0 A.T
    · change B ≤ extendedFactorDiffusion A.T d.etaMax d.eta (t-u.1,z-u.2)
      simp only [extendedFactorDiffusion, ite_eq_left ht]
      change P.xi / Real.sqrt (Real.exp (z+1)+e) ≤
        P.xi / Real.sqrt (Real.exp (z-u.2)+e)
      exact div_le_div_of_nonneg_left hξ.le
        (Real.sqrt_pos.mpr (add_pos (Real.exp_pos _) he))
        (Real.sqrt_le_sqrt (add_le_add (Real.exp_le_exp.mpr (by linarith [hsup.1])) (le_refl e)))
    · change B ≤ extendedFactorDiffusion A.T d.etaMax d.eta (t-u.1,z-u.2)
      simp only [extendedFactorDiffusion, ite_eq_right ht]
      change P.xi / Real.sqrt (Real.exp (z+1)+e) ≤ P.xi / Real.sqrt e
      exact div_le_div_of_nonneg_left hξ.le (Real.sqrt_pos.mpr he)
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (Real.exp_pos _).le))
  have hmean : B ≤ lsvMollify k f (t,z) := by
    rw [lsvMollify_eq_kernel_average]
    have hi := positive_factor_average_integrable k f hm d.etaMax d.etaMax_pos.le hf t z
    have h := integral_mono_ae (integrable_const B) hi hlow
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hη : B ≤ η := hmean.trans
    (periodicFactorDiffusion_centered_bounds k f hm d.etaMax d.etaMax_pos.le hf t z hz).1
  refine ⟨hB.trans_le hη, ?_⟩
  have hinv := (inv_le_inv₀ (hB.trans_le hη) hB).mpr hη
  refine (pow_le_pow_left₀ (inv_nonneg.mpr (hB.trans_le hη).le) hinv 2).trans_eq ?_
  dsimp only [B]
  rw [inv_div, div_pow, Real.sq_sqrt (add_pos (Real.exp_pos _) he).le]


/-- The selected torus laws and their centred densities have the same
exponential moment on one measurable set of times per inner approximation. -/
theorem cir_torus_density_moment_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (r : ℝ) (hr : -P.nu < r) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let p := d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
          (clippedInitialLaw μ n) (Q.subsequence j)
        ∀ᵐ t ∂compactTimeMeasure A.T,
          Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)*p (t,z)) volume ∧
          (∫ z : ℝ × ℝ, Real.exp (r*z.2)*p (t,z) ∂volume) ≤ B := by
  intro G
  obtain ⟨B,hB,h⟩ := cir_torus_exponential_moment_tails A P μ hpos hprice hpositive hinverse r hr
  refine ⟨B,hB,?_⟩
  intro n Q d
  obtain ⟨j₀,hj⟩ := h n
  refine ⟨j₀,?_⟩
  intro j hj₀ p
  let k := Q.subsequence j
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have he : ∀ᵐ t ∂compactTimeMeasure A.T,
      (d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k t :
        Measure (ℝ × ℝ)) = volume.withDensity (fun z => ENNReal.ofReal (p (t,z))) :=
    S.centeredLaw_density_measure_timewise hg L
  have hp0 : ∀ᵐ t ∂compactTimeMeasure A.T, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), 0 ≤ p (t,z) :=
    Measure.ae_ae_of_ae_prod (d.periodicEntropyFamilyDensity_nonnegative A.T_pos 1
      (by norm_num) (clippedInitialLaw μ n) k)
  filter_upwards [he,hp0,ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
    with t ht ht0 htT
  have hpm : Measurable (fun z : ℝ × ℝ => p (t,z)) :=
    (S.centeredDensity_measurable L).comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi,hb⟩ := hj j hj₀ ⟨t,htT⟩
  change Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2))
    (d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k t :
      Measure (ℝ × ℝ)) at hi
  change (∫ z : ℝ × ℝ, Real.exp (r*z.2) ∂(d.periodicEntropyFamilyLaw A.T_pos 1
    (by norm_num) (clippedInitialLaw μ n) k t : Measure (ℝ × ℝ))) ≤ B at hb
  rw [ht,integrable_withDensity_iff hpm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    at hi
  rw [ht,integral_withDensity_ofReal volume (fun z => p (t,z)) hpm.aemeasurable ht0] at hb
  refine ⟨hi.congr (ht0.mono (fun z hz => by
    dsimp only
    rw [ENNReal.toReal_ofReal hz])), ?_⟩
  simpa only [smul_eq_mul, mul_comm] using hb


private theorem centered_support_of_nonzero
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (k : ℕ) (w : ℝ × (ℝ × ℝ))
    (hw : (regularized_coefficients A P n).periodicEntropyFamilyDensity A.T_pos 1
      (by norm_num) (clippedInitialLaw μ n) k w ≠ 0) :
    |w.2.1| ≤ driftTorusRadius k ∧ |w.2.2| ≤ driftTorusRadius k := by
  let d := regularized_coefficients A P n
  let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  change (F.systems k).centeredDensity (F.limit k) w ≠ 0 at hw
  unfold ClassicalSelectedFiniteDensitySequence.centeredDensity at hw
  have hc : (w.2.1+g.initial.Lx/2,w.2.2+g.initial.Ly/2) ∈
      Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := by
    by_contra hb
    exact hw (indicator_of_notMem hb _)
  have heX : g.initial.Lx = 2*driftTorusRadius k := rfl
  have heY : g.initial.Ly = 2*driftTorusRadius k := rfl
  rcases hc with ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
  rw [heX] at hx₀ hx₁
  rw [heY] at hy₀ hy₁
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem periodic_weight_of_exp_bound
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (k : ℕ) (r C B F : ℝ) (_hC : 0 ≤ C) (hF : 0 ≤ F)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w)
    (hbound : ∀ w : ℝ × (ℝ × ℝ), |w.2.1| ≤ driftTorusRadius k →
      |w.2.2| ≤ driftTorusRadius k → f w ≤ C + F*Real.exp (r*w.2.2))
    (hexp :
      let p := (regularized_coefficients A P n).periodicEntropyFamilyDensity A.T_pos 1
        (by norm_num) (clippedInitialLaw μ n) k
      ∀ᵐ t ∂compactTimeMeasure A.T,
        Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)*p (t,z)) volume ∧
        (∫ z : ℝ × ℝ, Real.exp (r*z.2)*p (t,z) ∂volume) ≤ B) :
    let p := (regularized_coefficients A P n).periodicEntropyFamilyDensity A.T_pos 1
        (by norm_num) (clippedInitialLaw μ n) k
    ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun z : ℝ × ℝ => f (t,z)*p (t,z)) volume ∧
      (∫ z : ℝ × ℝ, f (t,z)*p (t,z) ∂volume) ≤ C + F*B := by
  intro p
  let d := regularized_coefficients A P n
  let S := (d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)).systems k
  let L := (d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)).limit k
  have hp := d.periodicEntropyFamilyDensity_integrable A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k
  have hpi := ((integrable_prod_iff hp.aestronglyMeasurable).1 hp).1
  have hp0 := Measure.ae_ae_of_ae_prod (d.periodicEntropyFamilyDensity_nonnegative
    A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k)
  have hmass := d.periodicEntropyFamilyDensity_unit_slices A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k
  filter_upwards [hpi, hp0, hmass, hexp] with t hpI hp₀ hp₁ hE
  have hpm : Measurable (fun z : ℝ × ℝ => p (t,z)) :=
    (S.centeredDensity_measurable L).comp (measurable_const.prodMk measurable_id)
  have hDom : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), f (t,z)*p (t,z) ≤
      C*p (t,z)+F*(Real.exp (r*z.2)*p (t,z)) := by
    filter_upwards [hp₀] with z hz
    by_cases hz₀ : p (t,z)=0
    · simp [hz₀]
    · have hmem := centered_support_of_nonzero (A := A) (P := P) (μ := μ) (n := n) k (t,z) hz₀
      calc
        _ ≤ (C+F*Real.exp (r*z.2))*p (t,z) :=
          mul_le_mul_of_nonneg_right (hbound (t,z) hmem.1 hmem.2) hz
        _ = _ := by ring
  have hDi : Integrable (fun z => C*p (t,z)+F*(Real.exp (r*z.2)*p (t,z))) volume :=
    (hpI.const_mul C).add (hE.1.const_mul F)
  have hI : Integrable (fun z => f (t,z)*p (t,z)) volume := by
    apply hDi.mono' (((hf.comp (measurable_const.prodMk measurable_id)).mul hpm).aestronglyMeasurable)
    filter_upwards [hp₀,hDom] with z hz hb
    change ‖f (t,z)*p (t,z)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 (t,z)) hz)]
    exact hb
  refine ⟨hI,(integral_mono_ae hI hDi hDom).trans ?_⟩
  rw [integral_add (hpI.const_mul C) (hE.1.const_mul F),
    integral_const_mul, integral_const_mul, hp₁, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE.2 hF)

/-- Positive and admissible inverse powers of the actual periodic variance
have a uniform budget on the tails of the selected periodic approximations. -/
theorem cir_torus_variance_moment_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (r : ℝ) (hr : -P.nu < r) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let p := d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
          (clippedInitialLaw μ n) k
        let V := originalVarianceApproximation A.T k d.ell
        ∀ᵐ t ∂compactTimeMeasure A.T,
          Integrable (fun z : ℝ × ℝ => (V (t,z))^r*p (t,z)) volume ∧
          (∫ z : ℝ × ℝ, (V (t,z))^r*p (t,z) ∂volume) ≤ B := by
  intro G
  obtain ⟨B,hB,h⟩ := cir_torus_density_moment_tails A P μ hpos hprice hpositive hinverse r hr
  refine ⟨1+Real.exp |r| * B,add_nonneg zero_le_one (mul_nonneg (Real.exp_pos _).le hB),?_⟩
  intro n Q d
  obtain ⟨j₀,hj⟩ := h n
  refine ⟨j₀,?_⟩
  intro j hj₀ k p V
  let ell := originalLogVarianceApproximation A.T k d.ell
  have hm : Measurable ell :=
    ((originalLogVarianceApproximation_properties d.T d.ell d.ell_measurable
      d.ell_subquadratic).1 k).continuous.measurable
  have hf : Measurable (fun w => V w ^ r) := by
    change Measurable (fun w => Real.exp (ell w) ^ r)
    simp_rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact (hm.mul_const r).exp
  refine periodic_weight_of_exp_bound (A := A) (P := P) (μ := μ) (n := n) k r 1 B
    (Real.exp |r|) zero_le_one (Real.exp_pos _).le (fun w => V w ^ r) hf
    (fun w => Real.rpow_nonneg (Real.exp_pos _).le _) ?_ (hj j hj₀)
  intro w hx hy
  obtain ⟨hl,hu⟩ := cir_periodic_log_variance_bounds A P n k w.1 w.2.1 w.2.2 hx hy
  change Real.exp (ell w) ^ r ≤ 1 + Real.exp |r| * Real.exp (r*w.2.2)
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (ell w)]
  by_cases hr0 : 0 ≤ r
  · rw [abs_of_nonneg hr0]
    exact (logvariance_power_envelope (ell w) w.2.2 r hr0 hl hu).1
  · have hs : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr0)
    rw [abs_of_neg (lt_of_not_ge hr0)]
    simpa only [neg_neg] using (logvariance_power_envelope (ell w) w.2.2 (-r) hs hl hu).2


/-- The factor cost for coercivity is uniformly bounded in the centred
periodic densities, with only a first positive physical moment in the bound. -/
theorem cir_torus_inverse_factor_moment_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let p := d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
          (clippedInitialLaw μ n) k
        let η := originalDiffusionApproximation A.T d.etaMax k d.eta
        ∀ᵐ t ∂compactTimeMeasure A.T,
          Integrable (fun z : ℝ × ℝ => (η (t,z.2))⁻¹ ^ (2 : ℕ)*p (t,z)) volume ∧
          (∫ z : ℝ × ℝ, (η (t,z.2))⁻¹ ^ (2 : ℕ)*p (t,z) ∂volume) ≤ B := by
  intro G
  have hr : -P.nu < 1 := by linarith [P.one_lt_nu]
  obtain ⟨B,hB,h⟩ := cir_torus_density_moment_tails A P μ hpos hprice hpositive hinverse 1 hr
  let C := 1/P.xi^2
  let D := Real.exp 1/P.xi^2
  have hC : 0 < C := div_pos zero_lt_one (sq_pos_of_pos P.xi_pos)
  have hD : 0 ≤ D := div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine ⟨C+D*B,add_pos_of_pos_of_nonneg hC (mul_nonneg hD hB),?_⟩
  intro n Q d
  obtain ⟨j₀,hj⟩ := h n
  refine ⟨j₀,?_⟩
  intro j hj₀ k p η
  have hη : Measurable η := ((originalDiffusionApproximation_properties d.T d.etaMax
    d.etaMax_pos d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).1 k).continuous.measurable
  let f := fun w : ℝ × (ℝ × ℝ) => (η (w.1,w.2.2))⁻¹ ^ (2 : ℕ)
  have hm : Measurable f :=
    (measurable_inv.comp (hη.comp (measurable_fst.prodMk measurable_snd.snd))).pow_const 2
  refine periodic_weight_of_exp_bound (A := A) (P := P) (μ := μ) (n := n) k 1 C B D
    hC.le hD f hm (fun _ => sq_nonneg _) ?_ (hj j hj₀)
  intro w _ hw
  have hε : epsilon n ≤ 1 := by
    unfold epsilon
    apply inv_le_one_of_one_le₀
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ (Real.exp (w.2.2+1)+epsilon n)/P.xi^2 :=
      (cir_periodic_inverse_variance_bound A P n k w.1 w.2.2 hw).2
    _ ≤ (Real.exp (w.2.2+1)+1)/P.xi^2 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hε) (sq_nonneg _)
    _ = _ := by
      dsimp [C,D]
      rw [one_mul,Real.exp_add]
      ring


/-- The factor source terms computed from the actual original log-coordinate
coefficient fields and their selected weak derivatives. -/
def cirLogEntropyH (A : LocalVariance) (P : CIRParameters) (n : ℕ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let d := regularized_coefficients A P n
  let h := regularized_source_derivatives A P n
  let u := (w.1,w.2.2)
  let K := d.rho w * h.etaY u + d.eta u * h.rhoY w +
    d.rho w * d.eta u / 2 * h.ellY w
  let D := d.b u / d.eta u - h.etaY u
  K^2+D^2

private theorem cirLogEntropyH_formula (A : LocalVariance) (P : CIRParameters)
    (n : ℕ) (w : ℝ × (ℝ × ℝ)) :
    let y := Real.exp w.2.2
    let e := epsilon n
    let q := Real.sqrt (y+e)
    cirLogEntropyH A P n w =
      (P.rho*(P.xi*e/(2*q^3)))^2 +
      (P.kappa*(P.theta-y)*q/(P.xi*y)-P.xi*e/(2*q^3))^2 := by
  intro y e q
  have hy : 0 < y := Real.exp_pos _
  have he : 0 < e := epsilon_pos n
  have hq : 0 < q := Real.sqrt_pos.mpr (add_pos hy he)
  have hq2 : q^2 = y+e := Real.sq_sqrt (add_pos hy he).le
  change (P.rho * (-(P.xi*y/(2*(y+e)*q))) + P.xi/q*0 +
    P.rho*(P.xi/q)/2*1)^2 +
    (regularizedDrift P.kappa P.theta P.xi e y/(P.xi/q) - (-(P.xi*y/(2*(y+e)*q))))^2 = _
  unfold regularizedDrift
  rw [← hq2, show 2*q^2*q=2*q^3 by ring]
  simp only [mul_zero,add_zero,mul_one]
  have hK := source_K_identity P.xi P.rho y e q hq hq2
  have hD := source_driftRem_identity P.kappa P.theta P.xi y e q P.xi_pos hy hq hq2
  simp only [neg_mul, neg_div] at hK hD
  rw [hK,hD]

private theorem cirLogEntropyH_bound (A : LocalVariance) (P : CIRParameters)
    (n : ℕ) (w : ℝ × (ℝ × ℝ)) :
    cirLogEntropyH A P n w ≤
      4*(P.kappa^2/P.xi^2)*(P.theta^2*Real.exp (-w.2.2)+Real.exp w.2.2+
        P.theta^2*(epsilon n*Real.exp (-2*w.2.2))+epsilon n) +
      (P.rho^2+2)*(P.xi^2/4)*Real.exp (-w.2.2) := by
  let z := w.2.2
  let y := Real.exp z
  let e := epsilon n
  let q := Real.sqrt (y+e)
  have hy : 0 < y := Real.exp_pos _
  have he : 0 < e := epsilon_pos n
  have hq : 0 < q := Real.sqrt_pos.mpr (add_pos hy he)
  have hq2 : q^2 = y+e := Real.sq_sqrt (add_pos hy he).le
  rw [cirLogEntropyH_formula]
  have h := entropy_H_square_bound P.kappa P.theta P.xi P.rho y e q
    P.xi_pos hy he.le hq hq2
  refine h.trans_eq ?_
  have h₁ : Real.exp (-z) = y⁻¹ := Real.exp_neg _
  have h₂ : Real.exp (-2*z) = (y^2)⁻¹ := by
    rw [show -2*z= -(z+z) by ring,Real.exp_neg,Real.exp_add]
    change (y*y)⁻¹ = (y^2)⁻¹
    rw [pow_two]
  change _ = 4*(P.kappa^2/P.xi^2)*(P.theta^2*Real.exp (-z)+y+
      P.theta^2*(e*Real.exp (-2*z))+e)+(P.rho^2+2)*(P.xi^2/4)*Real.exp (-z)
  rw [h₁,h₂]
  field_simp [hy.ne',P.xi_pos.ne']


private theorem cirLogEntropyH_measurable (A : LocalVariance) (P : CIRParameters) (n : ℕ) :
    Measurable (cirLogEntropyH A P n) := by
  let a := regularized_coefficients A P n
  let h := regularized_source_derivatives A P n
  have hu : Measurable (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hη := a.eta_measurable.comp hu
  have hηY := h.etaY_measurable.comp hu
  have hDr := ((a.b_measurable.comp hu).div hη).sub hηY
  have hK := ((a.rho_measurable.mul hηY).add (hη.mul h.rhoY_measurable)).add
    (((a.rho_measurable.mul hη).div_const 2).mul h.ellY_measurable)
  exact (hK.pow_const 2).add (hDr.pow_const 2)

/-- The factor entropy source on the original log-coordinate approximants
has a uniform time-integrated bound under the strict Feller condition. -/
theorem cir_log_entropy_source_integrated_bound
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (cirLogEntropyH A P n) Ω ∧
        (∫ w, cirLogEntropyH A P n w ∂Ω) ≤ B := by
  intro G
  obtain ⟨hpowers,hinv⟩ := cir_uniform_moments A P μ hpos hprice hpositive hinverse
  obtain ⟨U,hU,hUp⟩ := hpowers 1 zero_lt_one
  obtain ⟨N,hN,hNp⟩ := hinv 1 zero_lt_one P.one_lt_nu
  obtain ⟨D,hD,hJ⟩ := cir_integrated_defect A P μ hpos hprice hpositive hinverse
  let c := 4*(P.kappa^2/P.xi^2)
  let d := (P.rho^2+2)*(P.xi^2/4)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let B := c*(P.theta^2*(A.T*N)+A.T*U+P.theta^2*D+A.T) + d*(A.T*N)
  have hB : 0 ≤ B := by
    have := A.T_pos
    dsimp only [B]
    positivity
  refine ⟨B,hB,?_⟩
  intro n Q Ω
  let e := epsilon n
  let M := fun w : ℝ × (ℝ × ℝ) => Real.exp (-1*w.2.2)
  let L := fun w : ℝ × (ℝ × ℝ) => Real.exp (1*w.2.2)
  let J := fun w : ℝ × (ℝ × ℝ) => e*Real.exp (-2*w.2.2)
  let H := cirLogEntropyH A P n
  let F := fun w => c*(P.theta^2*M w+L w+P.theta^2*J w+e) + d*M w
  have hiL : Integrable L Ω := fixed_approximation_factor_exponential_occupation (G n) hpos 1
  have hiM : Integrable M Ω := fixed_approximation_factor_exponential_occupation (G n) hpos (-1)
  have hiJ : Integrable J Ω := (hJ n).1
  have hiF : Integrable F Ω :=
    (((((hiM.const_mul (P.theta^2)).add hiL).add
      (hiJ.const_mul (P.theta^2))).add (integrable_const e)).const_mul c).add (hiM.const_mul d)
  have hF (w : ℝ × (ℝ × ℝ)) : H w ≤ F w := by
    have h := cirLogEntropyH_bound A P n w
    simpa only [H,F,M,L,J,e,c,d,neg_one_mul,one_mul] using h
  have hH0 (w : ℝ × (ℝ × ℝ)) : 0 ≤ H w := by dsimp [H,cirLogEntropyH]; positivity
  have hHm : Measurable H := cirLogEntropyH_measurable A P n
  have hiH : Integrable H Ω := hiF.mono' hHm.aestronglyMeasurable
    (ae_of_all _ (fun w => by rw [Real.norm_of_nonneg (hH0 w)]; exact hF w))
  refine ⟨hiH,(integral_mono hiH hiF hF).trans ?_⟩
  have hExp (r N : ℝ) (hb : ∀ t ∈ Icc 0 A.T,
      (∫ z, Real.exp (r*z.2) ∂(Q.law t : Measure (ℝ × ℝ))) ≤ N) :
      (∫ w : ℝ × (ℝ × ℝ), Real.exp (r*w.2.2) ∂Ω) ≤ A.T*N := by
    rw [Measure.integral_compProd (fixed_approximation_factor_exponential_occupation (G n) hpos r)]
    calc
      _ ≤ ∫ _ : ℝ, N ∂compactTimeMeasure A.T := by
        apply integral_mono_of_nonneg
          (ae_of_all _ (fun t => integral_nonneg (fun z => (Real.exp_pos _).le)))
          (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
          with t ht
        exact hb t ht
      _ = _ := by
        simp [compactTimeMeasure, integral_const, measureReal_def, Real.volume_Icc, A.T_pos.le]
  have hLI := hExp 1 U (fun t ht => (hUp n t ht).2)
  have hMI := hExp (-1) N (fun t ht => (hNp n t ht).2)
  have he : 0 < e := epsilon_pos n
  have he₁ : e ≤ 1 := by
    dsimp [e,epsilon]
    apply inv_le_one_of_one_le₀
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hJI : (∫ w, J w ∂Ω) ≤ D := ((hJ n).2).trans
    (mul_le_of_le_one_right hD (Real.rpow_le_one he.le he₁ (cirDefectExponent_bounds P).1.le))
  have hconst : ∫ _ : ℝ × (ℝ × ℝ), e ∂Ω = A.T*e := by
    rw [Measure.integral_compProd (integrable_const e)]
    simp [compactTimeMeasure, integral_const, measureReal_def, Real.volume_Icc, A.T_pos.le,
      narrowContinuousKernel]
  have hFval :
      (∫ w, F w ∂Ω) =
        c*(P.theta^2*(∫ w, M w ∂Ω)+(∫ w, L w ∂Ω)+P.theta^2*(∫ w, J w ∂Ω)+A.T*e) +
          d*(∫ w, M w ∂Ω) := by
    have h₀ := integral_add (((((hiM.const_mul (P.theta^2)).add hiL).add
      (hiJ.const_mul (P.theta^2))).add (integrable_const e)).const_mul c) (hiM.const_mul d)
    change (∫ w, F w ∂Ω) = _ at h₀
    have h₁ := integral_add (((hiM.const_mul (P.theta^2)).add hiL).add
      (hiJ.const_mul (P.theta^2))) (integrable_const e)
    have h₂ := integral_add ((hiM.const_mul (P.theta^2)).add hiL) (hiJ.const_mul (P.theta^2))
    have h₃ := integral_add (hiM.const_mul (P.theta^2)) hiL
    simp only [Pi.add_apply] at h₀ h₁ h₂ h₃
    rw [h₀,integral_const_mul,integral_const_mul,h₁,h₂,h₃,
      integral_const_mul,integral_const_mul,hconst]
  rw [hFval]
  change (∫ w, L w ∂Ω) ≤ _ at hLI
  change (∫ w, M w ∂Ω) ≤ _ at hMI
  apply add_le_add _ (mul_le_mul_of_nonneg_left hMI hd)
  apply mul_le_mul_of_nonneg_left _ hc
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hMI (sq_nonneg _)) hLI)
    (mul_le_mul_of_nonneg_left hJI (sq_nonneg _)))
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he₁ A.T_pos.le)


-- Use the same translation as in centered_weighted_integrability_and_integral,
-- at a single time, with its zero extension outside the rectangle.
private theorem centered_slice_weight_transfer {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (L : S.StrongDensityLimit)
    (t : ℝ) (U : ℝ × ℝ → ℝ) :
    let ν := rectangleMeasure g.initial.Lx g.initial.Ly
    let c : ℝ × ℝ := (g.initial.Lx/2,g.initial.Ly/2)
    (Integrable (fun z => U z*S.centeredDensity L (t,z)) volume ↔
      Integrable (fun z => U (z-c)*L.density (t,z)) ν) ∧
    (∫ z, U z*S.centeredDensity L (t,z) ∂volume) =
      ∫ z, U (z-c)*L.density (t,z) ∂ν := by
  intro ν c
  let R := Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
  let F := fun z : ℝ×ℝ => U z*S.centeredDensity L (t,z)
  let W := fun z : ℝ×ℝ => U (z-c)*L.density (t,z)
  have he : (fun z => F (z+ -c)) = R.indicator W := by
    funext z
    have hc : z+ -c=(z.1-g.initial.Lx/2,z.2-g.initial.Ly/2) := by
      ext <;> simp [c,sub_eq_add_neg]
    dsimp only [F]
    rw [hc, S.centeredDensity_translate L t z]
    by_cases hz : z ∈ R
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      rfl
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  let m := (volume : Measure (ℝ×ℝ))
  have hm : MeasurePreserving (fun z : ℝ×ℝ => z+ -c) m m :=
    measurePreserving_add_right volume (-c)
  have hmb : MeasurableEmbedding (fun z : ℝ×ℝ => z+ -c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hν : m.restrict R = ν := (Measure.prod_restrict _ _).symm
  constructor
  · have hh := hm.integrable_comp_emb hmb (g := F)
    change Integrable (fun z => F (z+ -c)) m ↔ Integrable F m at hh
    rw [he, integrable_indicator_iff hR,IntegrableOn,hν] at hh
    exact hh.symm
  · have hh := hm.integral_comp hmb F
    change (∫ z, F (z+ -c) ∂m) = ∫ z, F z ∂m at hh
    rw [he,integral_indicator hR,hν] at hh
    exact hh.symm

/-- The factor cost on the rectangular weak solution, as used by the
existing entropy coercivity theorem, is bounded on the same inner tail. -/
theorem cir_torus_rectangle_inverse_factor_budget
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
        let L := F.limit k
        ∀ᵐ t ∂compactTimeMeasure A.T,
          (∫ z, L.density (t,z)/(g.timeEta (t,z.2))^2
            ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B := by
  intro G
  obtain ⟨B,hB,h⟩ := cir_torus_inverse_factor_moment_tails A P μ hpos hprice hpositive hinverse
  refine ⟨B,hB,?_⟩
  intro n Q d F
  obtain ⟨j₀,hj⟩ := h n
  refine ⟨j₀,?_⟩
  intro j hj₀ k g L
  let S := F.systems k
  let c : ℝ × ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c.2 = driftTorusRadius k := by
    change (2*driftTorusRadius k)/2 = _
    ring
  let η := originalDiffusionApproximation A.T d.etaMax k d.eta
  filter_upwards [hj j hj₀] with t ht
  have he := (centered_slice_weight_transfer S L t (fun z => (η (t,z.2))⁻¹ ^ (2 : ℕ))).2
  change _ = ∫ z, (η (t,(z-c).2))⁻¹ ^ (2 : ℕ)*L.density (t,z)
    ∂rectangleMeasure g.initial.Lx g.initial.Ly at he
  have hη (z : ℝ × ℝ) : η (t,(z-c).2) = g.timeEta (t,z.2) := by
    change η (t,z.2-c.2) = (d.rectangleCoefficients k t).eta z.2
    rw [(d.rectangleCoefficients_identification k t).2.1,hc]
    rfl
  have hw :
      (fun z => (η (t,(z-c).2))⁻¹ ^ (2 : ℕ)*L.density (t,z)) =
        fun z => L.density (t,z)/(g.timeEta (t,z.2))^2 := by
    funext z
    rw [hη,inv_pow,div_eq_inv_mul]
  rw [hw] at he
  rw [← he]
  exact ht.2


/-- The selected periodic conditional entropies have a common lower bound.
The quadratic reference acts on the centred factor, so the torus radius
does not enter the constant. -/
theorem cir_torus_entropy_lower_tail
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        ∀ᵐ t ∂compactTimeMeasure A.T, -B ≤ (F.systems k).limitConditionalEntropy (F.limit k) t := by
  intro G
  have hn := P.one_lt_nu
  obtain ⟨U,hU,hp⟩ := cir_torus_density_moment_tails A P μ hpos hprice hpositive hinverse 1 (by linarith)
  obtain ⟨N,hN,hm⟩ := cir_torus_density_moment_tails A P μ hpos hprice hpositive hinverse (-1) (by linarith)
  let C := 4*(U+N)+|Real.log (Real.sqrt Real.pi)|
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n Q d F
  obtain ⟨jp,hjp⟩ := hp n
  obtain ⟨jm,hjm⟩ := hm n
  refine ⟨max jp jm,?_⟩
  intro j hj k
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let p := S.centeredDensity L
  have hp0 : ∀ᵐ t ∂compactTimeMeasure A.T, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), 0 ≤ p (t,z) :=
    Measure.ae_ae_of_ae_prod (d.periodicEntropyFamilyDensity_nonnegative
      A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k)
  filter_upwards [hjp j ((le_max_left _ _).trans hj), hjm j ((le_max_right _ _).trans hj),
    S.actual_limit_entropy_gaussian_lower L (g.initial.Ly/2),hp0]
    with t hp hm hEnt ht
  change Integrable (fun z : ℝ × ℝ => Real.exp (1*z.2)*p (t,z)) volume ∧
    (∫ z, Real.exp (1*z.2)*p (t,z) ∂volume) ≤ U at hp
  change Integrable (fun z : ℝ × ℝ => Real.exp (-1*z.2)*p (t,z)) volume ∧
    (∫ z, Real.exp (-1*z.2)*p (t,z) ∂volume) ≤ N at hm
  simp only [one_mul,neg_one_mul] at hp hm
  have hb : (∫ z : ℝ × ℝ, z.2^2*p (t,z) ∂volume) ≤ 4*(U+N) := by
    calc
      _ ≤ ∫ z : ℝ × ℝ, 4*(Real.exp z.2*p (t,z)+Real.exp (-z.2)*p (t,z)) ∂volume := by
        apply integral_mono_of_nonneg (ht.mono (fun _ hz => mul_nonneg (sq_nonneg _) hz))
          ((hp.1.add hm.1).const_mul 4)
        filter_upwards [ht] with z hz
        have h := mul_le_mul_of_nonneg_right (log_square_moment_envelope z.2) hz
        convert h using 1 <;> simp only [Pi.add_apply] <;> ring
      _ ≤ _ := by
        rw [integral_const_mul,integral_add hp.1 hm.1]
        exact mul_le_mul_of_nonneg_left (add_le_add hp.2 hm.2) (by norm_num)
  have he := (centered_slice_weight_transfer S L t (fun z => z.2^2)).2
  have hMom :
      S.densityMoment L (fun z => (z.2-g.initial.Ly/2)^2) t =
        (∫ z : ℝ × ℝ, z.2^2*p (t,z) ∂volume) := by
    rw [he]
    unfold ClassicalSelectedFiniteDensitySequence.densityMoment
    exact integral_congr_ae (ae_of_all _ (fun z => by rfl))
  rw [hMom] at hEnt
  dsimp only [C]
  linarith [le_abs_self (Real.log (Real.sqrt Real.pi))]


/-- The Hölder budgets apply to the actual rectangular densities after
transporting both primitive variance weights through the centring map. -/
theorem cir_torus_conditional_budget_tails
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (β : ℝ) (hβ : 1 ≤ β) (hβν : β < P.nu) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
        let L := F.limit k
        let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
        let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
        ∀ᵐ t ∂activeTimeMeasure A.T,
          let p := fun z => L.density (t,z)
          let V := fun z => g.timeV (t,z)
          let q := fun x => g.q (t,x)
          let M := Calibration.conditionalMoment (ν := ψ) p V q
          let K := fun x => M x*Calibration.conditionalMoment (ν := ψ) p (fun z => (V z)⁻¹) q x-1
          Integrable (fun z => (V z/M z.1)^β*p z) (ϕ.prod ψ) ∧
          Integrable (fun z => ((V z/M z.1)⁻¹)^β*p z) (ϕ.prod ψ) ∧
          (∫ z, (V z/M z.1)^β*p z ∂ϕ.prod ψ) ≤ B ∧
          (∫ z, ((V z/M z.1)⁻¹)^β*p z ∂ϕ.prod ψ) ≤ B ∧
          (∀ᵐ x ∂ϕ, 0 ≤ K x) ∧
          Integrable (fun x => q x*(1+K x)^β) ϕ ∧
          Integrable (fun x => q x*(K x)^β) ϕ ∧
          (∫ x, q x*(1+K x)^β ∂ϕ) ≤ B ∧
          (∫ x, q x*(K x)^β ∂ϕ) ≤ B := by
  intro G
  let b := (1+P.nu/β)/2
  let a := b/(b-1)
  obtain ⟨hb,hβb,_⟩ := admissible_inverse_holder P.nu β hβ hβν
  have hab : a.HolderConjugate b := (holder_exponent_pair b hb).symm
  have hβa : -P.nu < β*a := by
    have := P.one_lt_nu
    linarith [mul_nonneg (show 0 ≤ β by linarith) hab.pos.le]
  have hβb' : -P.nu < -(β*b) := by change β*b < P.nu at hβb; linarith
  obtain ⟨U,hU,hP⟩ := cir_torus_variance_moment_tails A P μ hpos hprice hpositive hinverse (β*a) hβa
  obtain ⟨N,hN,hN₀⟩ := cir_torus_variance_moment_tails A P μ hpos hprice hpositive hinverse
    (-(β*b)) hβb'
  refine ⟨U^(1/a)*N^(1/b),mul_nonneg (Real.rpow_nonneg hU _) (Real.rpow_nonneg hN _),?_⟩
  intro n Q d F
  obtain ⟨jp,hjp⟩ := hP n
  obtain ⟨jm,hjm⟩ := hN₀ n
  refine ⟨max jp jm,?_⟩
  intro j hj k g L ϕ ψ
  let S := F.systems k
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have he : compactTimeMeasure A.T = activeTimeMeasure A.T := restrict_Ioc_eq_restrict_Icc.symm
  have hp := hjp j ((le_max_left _ _).trans hj)
  have hm := hjm j ((le_max_right _ _).trans hj)
  rw [he] at hp hm
  have hP0 := Measure.ae_ae_of_ae_prod
    (L.nonnegative.filter_mono (ae_mono (show (activeTimeMeasure A.T).prod (ϕ.prod ψ) ≤
      (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) from
        Measure.prod_mono Measure.restrict_le_self le_rfl)))
  let V := originalVarianceApproximation A.T k d.ell
  let c : ℝ × ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2) = _
    congr 1 <;> ring
  have hV (t : ℝ) (z : ℝ × ℝ) : V (t,z-c) = g.timeV (t,z) := by
    change V (t,z-c) = (d.rectangleCoefficients k t).V z
    rw [(d.rectangleCoefficients_identification k t).2.2.2.1,hc]
    rfl
  filter_upwards [hp,hm,hP0,S.actual_timewise_conditional_budgets hg L β a b hβ hab]
    with t ht₁ ht₂ ht₀ ht
  have h₁ := (centered_slice_weight_transfer S L t (fun z => (V (t,z))^(β*a))).2
  have h₂ := (centered_slice_weight_transfer S L t (fun z => (V (t,z))^(-(β*b)))).2
  change _ = ∫ z, (V (t,z-c))^(β*a)*L.density (t,z) ∂ϕ.prod ψ at h₁
  change _ = ∫ z, (V (t,z-c))^(-(β*b))*L.density (t,z) ∂ϕ.prod ψ at h₂
  simp_rw [hV] at h₁ h₂
  simp_rw [Real.rpow_neg_eq_inv_rpow] at h₂ ht₂
  have hB₁ : (∫ z, (g.timeV (t,z))^(β*a)*L.density (t,z) ∂ϕ.prod ψ) ≤ U := by
    rw [← h₁]
    exact ht₁.2
  have hB₂ : (∫ z, ((g.timeV (t,z))⁻¹)^(β*b)*L.density (t,z) ∂ϕ.prod ψ) ≤ N := by
    rw [← h₂]
    exact ht₂.2
  have hi₁ : 0 ≤ ∫ z, (g.timeV (t,z))^(β*a)*L.density (t,z) ∂ϕ.prod ψ :=
    integral_nonneg_of_ae (ht₀.mono (fun z hz =>
      mul_nonneg (Real.rpow_nonneg ((g.coeff t).pV z).le _) hz))
  have hi₂ : 0 ≤ ∫ z, ((g.timeV (t,z))⁻¹)^(β*b)*L.density (t,z) ∂ϕ.prod ψ :=
    integral_nonneg_of_ae (ht₀.mono (fun z hz =>
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ((g.coeff t).pV z).le) _) hz))
  have hB := mul_le_mul
    (Real.rpow_le_rpow hi₁ hB₁ (one_div_nonneg.mpr hab.pos.le))
    (Real.rpow_le_rpow hi₂ hB₂ (one_div_nonneg.mpr hab.symm.pos.le))
    (Real.rpow_nonneg hi₂ _) (Real.rpow_nonneg hU _)
  exact ⟨ht.1,ht.2.1,ht.2.2.1.trans hB,ht.2.2.2.1.trans hB,
    ht.2.2.2.2.1,ht.2.2.2.2.2.1,ht.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.1.trans hB,ht.2.2.2.2.2.2.2.2.trans hB⟩


-- The scalar multiplier admits any conjugate pair. The existing G0 lemma
-- uses the particular pair (2,2), which would exceed the CIR inverse budget.
private theorem periodic_J_holder_bound {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t : ℝ) (ht : t ∈ Icc 0 g.T)
    (lo hi D β b : ℝ) (hlo : 0 < lo) (hβb : β.HolderConjugate b)
    (ha : ∀ x, lo ≤ g.a (t,x) ∧ g.a (t,x) ≤ hi)
    (hD : ∀ x, |partialY g.a (t,x)| ≤ D)
    (hK0 : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      0 ≤ S.limitEntropyKField L (t,x))
    (hiK : Integrable (fun x => g.q (t,x)*(S.limitEntropyKField L (t,x))^β)
      (volume.restrict (Icc 0 g.initial.Lx))) :
    S.limitEntropyJSource L t ≤ (3*(D^2+hi^2)/lo)*
      (∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(S.limitEntropyKField L (t,x))^β)^(1/β)*
      ((2:ℝ)^b*(1+∫ x in Icc 0 g.initial.Lx,
        g.q (t,x)*|g.qx (t,x)/g.q (t,x)|^(2*b)))^(1/b) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
  let q := fun x => g.q (t,x)
  let K := fun x => S.limitEntropyKField L (t,x)
  let σ := fun x => g.qx (t,x)/g.q (t,x)
  let C := 3*(D^2+hi^2)/lo
  have hC : 0 ≤ C := div_nonneg (by positivity) hlo.le
  have hq : Continuous q := g.continuous_q.comp (continuous_const.prodMk continuous_id)
  have hσ : Continuous σ := (g.continuous_qx.comp (continuous_const.prodMk continuous_id)).div
    hq (fun x => (g.positive_q t ht x).ne')
  have hq0 : ∀ᵐ x ∂ν, 0 ≤ q x := ae_of_all _ (fun x => (g.positive_q t ht x).le)
  have hiσ : Integrable (fun x => q x*|σ x|^(2*b)) ν :=
    (hq.mul (hσ.abs.rpow_const (fun _ => Or.inr (mul_nonneg (by norm_num) hβb.symm.pos.le)))).integrableOn_Icc
  have hh := scalar_J_holder_admissible q K σ β b hβb hq.measurable
    (S.limitEntropyKField_slice_measurable hg L t) hσ.measurable hq0 hK0 hq.integrableOn_Icc
    (g.mass_q t ht) hiK hiσ
  have he (x : ℝ) : S.limitEntropyJDensity L (t,x) =
      q x*((partialY g.a (t,x)+g.a (t,x)+g.a (t,x)*σ x)^2/g.a (t,x))*K x := by
    rw [ClassicalSelectedFiniteDensitySequence.limitEntropyJDensity,
      g.limitScalarJMultiplier_book_formula (t,x) ht]
    dsimp [q,K,σ]
    ring
  have hn : ∀ᵐ x ∂ν, 0 ≤ S.limitEntropyJDensity L (t,x) := by
    filter_upwards [hK0,hq0] with x hx hqx
    rw [he]
    exact mul_nonneg (mul_nonneg hqx (div_nonneg (sq_nonneg _) (g.positive_a t x).le)) hx
  have hdom : ∀ᵐ x ∂ν, S.limitEntropyJDensity L (t,x) ≤ C*(q x*(K x*(1+(σ x)^2))) := by
    filter_upwards [hK0,hq0] with x hx hqx
    rw [he]
    have hb := scalar_price_multiplier_quadratic_bound (g.a (t,x)) (partialY g.a (t,x))
      (σ x) lo hi D hlo (ha x).1 (ha x).2 (hD x)
    change _ ≤ C*(1+(σ x)^2) at hb
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hqx) hx]
  have h := integral_mono_of_nonneg hn (hh.1.const_mul C) hdom
  rw [integral_const_mul] at h
  have hbound := h.trans (mul_le_mul_of_nonneg_left hh.2 hC)
  unfold ClassicalSelectedFiniteDensitySequence.limitEntropyJSource
  exact hbound.trans_eq (by simp only [C,q,K,σ,mul_assoc,ν])

/-- The actual scalar-score entropy source is uniformly bounded away from
zero time. The exponent in the scalar score is conjugate to a CIR-admissible
conditional moment, with no restriction on the magnitude of the score order. -/
theorem cir_torus_J_budget_tail
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        ∀ᵐ t ∂volume.restrict (Ioc δ A.T),
          (F.systems k).limitEntropyJSource (F.limit k) t ≤ B := by
  intro G
  let β := (1+P.nu)/2
  have hν := P.one_lt_nu
  have hβ : 1 < β := by dsimp [β]; linarith
  have hβν : β < P.nu := by dsimp [β]; linarith
  let b := β/(β-1)
  have hβb : β.HolderConjugate b := holder_exponent_pair β hβ
  have hb : 0 < b := hβb.symm.pos
  let d₀ := regularized_coefficients A P 0
  obtain ⟨Kd,hKd,hval,hder⟩ : ∃ Kd : ℝ, 0 ≤ Kd ∧
      (∀ k w, A.amin ≤ originalLocalVarianceApproximation A.T A.amin k A.a w ∧
        originalLocalVarianceApproximation A.T A.amin k A.a w ≤ A.amax) ∧
      (∀ k t x, |deriv (fun y => originalLocalVarianceApproximation A.T A.amin k A.a (t,y)) x| +
        |deriv (deriv (fun y => originalLocalVarianceApproximation A.T A.amin k A.a (t,y))) x| ≤ Kd) := by
    obtain ⟨_,_,hv,⟨D,hD,hd⟩,_⟩ := originalLocalVarianceApproximation_properties
      A.T A.amin A.amax A.K A.amin_pos A.amin_le_amax A.K_nonneg A.a A.D A.DD
      A.measurable_a A.measurable_D A.measurable_DD A.bounds A.derivative_bounds A.weak
    exact ⟨D,hD,hv,hd⟩
  obtain ⟨Cs,hCs,hscore⟩ := d₀.scalarClassicalDensity_uniform_scores A.T_pos A.K (2*b)
    A.K_nonneg (by positivity) A.D A.DD A.measurable_D A.measurable_DD
    A.derivative_bounds A.weak
  obtain ⟨C,hC,hcond⟩ := cir_torus_conditional_budget_tails A P μ hpos hprice hpositive hinverse
    β hβ.le hβν
  let C₀ := 3*(Kd^2+A.amax^2)/A.amin
  let C₁ := ((2:ℝ)^b*(1+Cs*(1+(1/δ)^b)))^(1/b)
  have hC₀ : 0 ≤ C₀ := div_nonneg (by positivity) A.amin_pos.le
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₀*C^(1/β)*C₁,
    mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hC _)) hC₁,?_⟩
  intro n Q d F
  obtain ⟨j₀,hj⟩ := hcond n
  refine ⟨j₀,?_⟩
  intro j hj₀ k
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have hcoeff : g.a=(fun z=>originalLocalVarianceApproximation A.T A.amin k A.a
      (z.1,z.2-driftTorusRadius k)) :=
    (d.scalarWeakInput_identification A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).1
  have ha (t x : ℝ) : A.amin ≤ g.a (t,x) ∧ g.a (t,x) ≤ A.amax := by
    rw [hcoeff]
    exact hval k (t,x-driftTorusRadius k)
  have hax (t x : ℝ) : |partialY g.a (t,x)| ≤ Kd := by
    rw [← (smooth_slice_derivative_y g.a g.smooth_a t x).deriv, hcoeff]
    change |deriv (fun y => originalLocalVarianceApproximation A.T A.amin k A.a
      (t,y-driftTorusRadius k)) x| ≤ Kd
    rw [deriv_comp_sub_const (fun y => originalLocalVarianceApproximation A.T A.amin k A.a (t,y))
      (driftTorusRadius k) x]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hder k t (x-driftTorusRadius k))
  have hsub : Ioc δ A.T ⊆ Ioc 0 A.T := fun t ht => ⟨hδ.trans ht.1,ht.2⟩
  have htail := ae_restrict_of_ae_restrict_of_subset hsub (hj j hj₀)
  filter_upwards [htail,ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := δ) (b := A.T))]
    with t ht htδ
  have htT := hsub htδ
  have htC : t ∈ Icc 0 g.T := ⟨htT.1.le,htT.2⟩
  dsimp only at ht
  let I := Icc 0 g.initial.Lx
  let K := fun x => S.limitEntropyKField L (t,x)
  let σ := fun x => g.qx (t,x)/g.q (t,x)
  have hs : (∫ x in I,g.q (t,x)*|σ x|^(2*b)) ≤ Cs*(1+(1/t)^b) := by
    have hh := hscore k 1 (by norm_num) (clippedInitialLaw μ n) t htT
    have hpow : 2*b/2=b := by ring
    rw [hpow] at hh
    exact hh
  have hM : (∫ x in I,g.q (t,x)*|σ x|^(2*b)) ≤ Cs*(1+(1/δ)^b) := by
    have hle : (1/t)^b ≤ (1/δ)^b := Real.rpow_le_rpow
      (one_div_nonneg.mpr htT.1.le) (one_div_le_one_div_of_le hδ htδ.1.le) hb.le
    exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hCs.le)
  have hK0 : ∀ᵐ x ∂volume.restrict I, 0 ≤ K x := ht.2.2.2.2.1
  have hjb := periodic_J_holder_bound S hg L t htC A.amin A.amax Kd β b A.amin_pos
    hβb (ha t) (hax t) hK0 ht.2.2.2.2.2.2.1
  have hK : 0 ≤ ∫ x in I,g.q (t,x)*(K x)^β := integral_nonneg_of_ae
    (hK0.mono (fun x hx => mul_nonneg (g.positive_q t htC x).le (Real.rpow_nonneg hx _)))
  have hs0 : 0 ≤ ∫ x in I,g.q (t,x)*|σ x|^(2*b) := integral_nonneg
    (fun x => mul_nonneg (g.positive_q t htC x).le (Real.rpow_nonneg (abs_nonneg _) _))
  have hbK := Real.rpow_le_rpow hK ht.2.2.2.2.2.2.2.2 (one_div_nonneg.mpr hβb.pos.le)
  have hbS := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) b)
    (add_nonneg zero_le_one hs0))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hM) (Real.rpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) b))
    (one_div_nonneg.mpr hb.le)
  exact hjb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbK hC₀) hbS
    (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) b) (add_nonneg zero_le_one hs0)) _)
    (mul_nonneg hC₀ (Real.rpow_nonneg hC _)))


private def centeredSourceField (W : ℕ → CoefficientSpace → ℝ)
    (k : ℕ) (w : CoefficientSpace) : ℝ :=
  W k (w.1,(w.2.1+driftTorusRadius k,w.2.2+driftTorusRadius k))

-- The G0 source-derivative proof uses this chain rule privately.
private theorem translate_spatial_derivative (F : CoefficientSpace → ℝ)
    (hF : ContDiff ℝ ∞ F) (c z v : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => F (t,w-c)) z v = fderiv ℝ F (t,z-c) (0,v) := by
  have hh := ((hF.differentiable (by simp) (t,z-c)).hasFDerivAt).comp z
    ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk ((hasFDerivAt_id z).sub_const c))
  simpa [Function.comp_def] using congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f v) hh.fderiv

private theorem centeredH_field_ae_tendsto
    (A : LocalVariance) (P : CIRParameters) (n : ℕ) :
    let d := regularized_coefficients A P n
    ∀ᵐ w ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun k => centeredSourceField d.classicalEntropyHField k w) atTop
        (𝓝 (cirLogEntropyH A P n w)) := by
  intro d
  let h := regularized_source_derivatives A P n
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  have hη := factor_statement_lift A.T _ (originalDiffusionApproximation_properties
    A.T d.etaMax d.etaMax_pos d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).2.2.2.2
  have hηY := factor_statement_lift A.T _ (originalDiffusionApproximation_derivative_properties
    A.T d.etaMax d.etaMax_pos d.eta h.etaY d.eta_measurable h.etaY_measurable
    d.eta_bounds h.etaY_growth h.etaY_weak).2
  have hb := factor_statement_lift A.T _ (originalDriftApproximation_properties A.T d.b
    d.b_measurable d.b_growth d.Cd d.Cd_nonneg d.b_one_sided).2.2.2.2
  have hℓ := (originalLogVarianceApproximation_derivative_properties A.T d.ell h.ellY
    d.ell_measurable h.ellY_measurable d.ell_subquadratic h.ellY_growth (0,1) h.ellY_weak).2
  have hρ := originalCorrelationApproximation_properties A.T d.rhoStar d.rhoStar_nonneg
    d.rho h.rhoY d.rho_measurable h.rhoY_measurable d.rho_bound h.rhoY_growth h.rhoY_weak
  have hρt := hρ.2.2.2.2.2
  rw [← compactTime_prod_volume] at hℓ hρt
  have ht : ∀ᵐ w ∂Ω, w.1 ∈ Icc 0 A.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hη,hηY,hb,hℓ,hρt,ht] with w he hey hbt hly hrt ht
  let u := (w.1,w.2.2)
  have he₀ : d.eta u ≠ 0 := (d.eta_bounds w.1 ht w.2.2).1.ne'
  have hK := (((hrt.1.mul hey).add (he.mul hrt.2)).add
    (((hrt.1.mul he).div_const 2).mul hly)).pow 2
  have hD := ((hbt.div he he₀).sub hey).pow 2
  have hlim := hK.add hD
  change Tendsto _ atTop (𝓝 (cirLogEntropyH A P n w)) at hlim
  refine hlim.congr (fun k => ?_)
  let R := driftTorusRadius k
  let x := w.2.1+R
  let z := w.2.2+R
  let c := d.rectangleCoefficients k w.1
  let e := fun y => originalDiffusionApproximation A.T d.etaMax k d.eta (w.1,y)
  let r := originalCorrelationApproximation A.T k d.rho
  let v := originalLogVarianceApproximation A.T k d.ell
  have hx : x-R=w.2.1 := add_sub_cancel_right _ _
  have hz : z-R=w.2.2 := add_sub_cancel_right _ _
  have hη₁ : c.eta z = e w.2.2 := by
    change (d.rectangleCoefficients k w.1).eta z = _
    rw [(d.rectangleCoefficients_identification k w.1).2.1]
    change e (z-R)=_
    rw [hz]
  have hη₂ : deriv c.eta z = deriv e w.2.2 := by
    change deriv (d.rectangleCoefficients k w.1).eta z = _
    rw [(d.rectangleCoefficients_identification k w.1).2.1]
    change deriv (fun y => e (y-R)) z=_
    rw [deriv_comp_sub_const,hz]
  have hb₁ : c.b z = originalDriftApproximation A.T k d.b u := by
    change (d.rectangleCoefficients k w.1).b z = _
    rw [(d.rectangleCoefficients_identification k w.1).2.2.1]
    change originalDriftApproximation A.T k d.b (w.1,z-R)=_
    rw [hz]
  have hr₁ : c.rho (x,z) = r w := by
    change (d.rectangleCoefficients k w.1).rho (x,z)=_
    rw [(d.rectangleCoefficients_identification k w.1).2.2.2.2]
    change r (w.1,(x-R,z-R))=_
    rw [hx,hz]
  have hr₂ : partialY c.rho (x,z) = fderiv ℝ r w (0,(0,1)) := by
    change partialY (d.rectangleCoefficients k w.1).rho (x,z)=_
    unfold partialY
    rw [(d.rectangleCoefficients_identification k w.1).2.2.2.2]
    change fderiv ℝ (fun z : ℝ × ℝ => r (w.1,z-(R,R))) (x,z) (0,1) = _
    rw [translate_spatial_derivative _ (hρ.1 k)]
    change fderiv ℝ r (w.1,(x-R,z-R)) (0,(0,1)) = _
    rw [hx,hz]
  have hv₁ : partialY c.V (x,z)/c.V (x,z) = fderiv ℝ v w (0,(0,1)) := by
    change d.classicalLogField (0,1) k (w.1,(x,z))=_
    rw [d.classical_log_field_identification]
    change fderiv ℝ v (w.1,(x-R,z-R)) (0,(0,1))=_
    rw [hx,hz]
  change _ = (c.rho (x,z)*deriv c.eta z+c.eta z*partialY c.rho (x,z)+
    c.rho (x,z)*c.eta z/2*(partialY c.V (x,z)/c.V (x,z)))^2 +
      (c.b z/c.eta z-deriv c.eta z)^2
  rw [hη₁,hη₂,hb₁,hr₁,hr₂,hv₁]
  rfl


-- Reuse the fixed-index Gaussian bound via the general rectangular weight
-- estimate. The inner family and its centred translation are unchanged.
private theorem fixed_centered_source_L2
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (W : ℕ → CoefficientSpace → ℝ) (hW : ∀ k, Measurable (W k))
    (hG : (regularized_coefficients A P n).HasClassicalGrowth W) :
    let d := regularized_coefficients A P n
    let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ,
      let k := G.curve.subsequence j
      let p := d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k
      let h := centeredSourceField W k
      Integrable (fun w => |h w|^(2 : ℝ)*p w) Ω ∧
        (∫ w, |h w|^(2 : ℝ)*p w ∂Ω) ≤ B := by
  intro d Ω
  let I := initial_log_approximation μ hpos
  have hI := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at hI
  have hi : Integrable (fun z : ℝ×ℝ => Real.exp (2*1*z.2^2))
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by simpa only [mul_one] using hI
  obtain ⟨B,hB,h⟩ := d.classical_actual_uniform_weight_powers A.T_pos 1 (by norm_num)
    (clippedInitialLaw μ n) hi W hW hG 2 (by norm_num)
  refine ⟨B,hB,?_⟩
  intro j k p h₀
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let U := fun w => |h₀ w|^(2 : ℝ)
  let c : ℝ×ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2)=_
    congr 1 <;> ring
  have hU (w : CoefficientSpace) : U (w.1,w.2-c) = |W k w|^(2 : ℝ) := by
    rw [hc]
    change |W k (w.1,(w.2.1-driftTorusRadius k+driftTorusRadius k,
      w.2.2-driftTorusRadius k+driftTorusRadius k))|^(2 : ℝ)=_
    rw [sub_add_cancel,sub_add_cancel,Prod.eta]
  have hiU : Integrable (fun w => L.density w*U (w.1,w.2-c)) S.occupationBase := by
    simpa only [hU] using (h k S L).1
  obtain ⟨hci,hcv⟩ := S.centered_weighted_integrability_and_integral L U hiU
  have hcI : Integrable (fun w => p w*U w) Ω := hci
  have hcV : (∫ w, p w*U w ∂Ω) ≤ B := by
    change (∫ w, p w*U w ∂Ω) =
      ∫ w,L.density w*U (w.1,w.2-c) ∂S.occupationBase at hcv
    rw [hcv]
    simpa only [hU] using (h k S L).2
  exact ⟨hcI.congr (ae_of_all _ (fun w => mul_comm _ _)),
    (integral_congr_ae (ae_of_all _ (fun w => mul_comm _ _))).trans_le hcV⟩

private theorem fixed_torus_source_product_limit
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (W : ℕ → CoefficientSpace → ℝ) (hW : ∀ k, Measurable (W k))
    (hG : (regularized_coefficients A P n).HasClassicalGrowth W)
    (H : CoefficientSpace → ℝ) (hH : Measurable H)
    (hlim : ∀ᵐ w ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun k => centeredSourceField W k w) atTop (𝓝 (H w))) :
    let d := regularized_coefficients A P n
    let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
    let p := fun j => d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n) (G.curve.subsequence j)
    let h := fun j => centeredSourceField W (G.curve.subsequence j)
    Integrable (fun w => H w*G.curve.density w) Ω ∧
    (∀ j,Integrable (fun w => h j w*p j w) Ω) ∧
    Tendsto (fun j => ∫ w, |h j w*p j w-H w*G.curve.density w| ∂Ω) atTop (𝓝 0) := by
  intro d Ω p h
  obtain ⟨B,_,hB⟩ := fixed_centered_source_L2 G hpos W hW hG
  apply weighted_products_from_strong_L1 p h G.curve.density H 2 B (by norm_num)
    (fun j => d.periodicEntropyFamilyDensity_integrable A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n) (G.curve.subsequence j)) G.curve.integrable
  · intro j
    let R := driftTorusRadius (G.curve.subsequence j)
    exact ((hW (G.curve.subsequence j)).comp (show Measurable (fun w : CoefficientSpace =>
      (w.1,(w.2.1+R,w.2.2+R))) by fun_prop)).aestronglyMeasurable
  · exact hH.aestronglyMeasurable
  · exact fun j => d.periodicEntropyFamilyDensity_nonnegative A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n) (G.curve.subsequence j)
  · exact hlim.mono (fun _ hw => hw.comp G.curve.strictMono.tendsto_atTop)
  · exact fun j => (hB j).1
  · exact fun j => (hB j).2
  · exact G.curve.strong_density


/-- The factor entropy source on the actual periodic approximants is bounded
in time integral, with no uniform pointwise inverse-square bound. -/
theorem cir_torus_H_budget_tail
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        (∫ t, (F.systems k).limitEntropyHSource (F.limit k) t ∂compactTimeMeasure A.T) ≤ B := by
  intro G
  obtain ⟨B,hB,h⟩ := cir_log_entropy_source_integrated_bound A P μ hpos hprice hpositive hinverse
  refine ⟨B+1,by linarith,?_⟩
  intro n Q d F
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  let p := fun j => d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
    (clippedInitialLaw μ n) (Q.subsequence j)
  let W := d.classicalEntropyHField
  let H := cirLogEntropyH A P n
  let h₀ := fun j => centeredSourceField W (Q.subsequence j)
  have hW (k : ℕ) : Measurable (W k) :=
    ((d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).timeEntropyH_continuous
      (d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n))).measurable
  have hG := d.classical_entropyH_growth (regularized_source_derivatives A P n)
  obtain ⟨hi,hj,hconv⟩ := fixed_torus_source_product_limit (G n) hpos W hW hG H
    (cirLogEntropyH_measurable A P n) (centeredH_field_ae_tendsto A P n)
  have hb : (∫ w, H w*Q.density w ∂Ω) ≤ B := by
    have hh := (h n).2
    have he := Q.occupation
    change compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous = Ω.withDensity
      (fun w => ENNReal.ofReal (Q.density w)) at he
    change (∫ w, H w ∂(compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous)) ≤ B at hh
    rw [he,integral_withDensity_ofReal Ω Q.density Q.measurable.aemeasurable
      (ae_of_all _ Q.nonnegative)] at hh
    simpa only [smul_eq_mul,mul_comm] using hh
  have hT : Tendsto (fun j => ∫ w, h₀ j w*p j w ∂Ω) atTop (𝓝 (∫ w,H w*Q.density w ∂Ω)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hconv
    intro j
    rw [← integral_sub (hj j) hi]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun w => h₀ j w*p j w-H w*Q.density w) (μ := Ω)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 (eventual_integral_upper _ _ B hb hT)
  refine ⟨j₀,?_⟩
  intro j hj₁ k
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let U := centeredSourceField W k
  let c : ℝ×ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2)=_
    congr 1 <;> ring
  have hU (w : CoefficientSpace) : U (w.1,w.2-c) = g.timeEntropyH w := by
    rw [hc]
    change W k (w.1,(w.2.1-driftTorusRadius k+driftTorusRadius k,
      w.2.2-driftTorusRadius k+driftTorusRadius k))=_
    rw [sub_add_cancel,sub_add_cancel,Prod.eta]
    rfl
  have hposU (w : CoefficientSpace) : 0 ≤ g.timeEntropyH w :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  let I := initial_log_approximation μ hpos
  have hI := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at hI
  have hIni : Integrable (fun z : ℝ×ℝ => Real.exp (2*1*z.2^2))
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by simpa only [mul_one] using hI
  obtain ⟨_,_,hBound⟩ := d.classical_actual_uniform_weight_powers A.T_pos 1 (by norm_num)
    (clippedInitialLaw μ n) hIni W hW hG 1 (by norm_num)
  have hI₀ : Integrable (fun w => L.density w*U (w.1,w.2-c)) S.occupationBase := by
    have hh := (hBound k S L).1
    change Integrable (fun w => L.density w*|g.timeEntropyH w|^(1 : ℝ)) S.occupationBase at hh
    simpa only [hU,Real.rpow_one,abs_of_nonneg (hposU _)] using hh
  have heq := (S.centered_weighted_integrability_and_integral L U hI₀).2
  change (∫ w, p j w*h₀ j w ∂Ω) =
    ∫ w,L.density w*U (w.1,w.2-c) ∂S.occupationBase at heq
  unfold ClassicalSelectedFiniteDensitySequence.occupationBase at heq
  rw [integral_prod _ hI₀] at heq
  change (∫ w, p j w*h₀ j w ∂Ω) = ∫ t, ∫ z, L.density (t,z)*U (t,z-c)
    ∂rectangleMeasure g.initial.Lx g.initial.Ly ∂compactTimeMeasure A.T at heq
  have he : (∫ t, S.limitEntropyHSource L t ∂compactTimeMeasure A.T) =
      ∫ w, p j w*h₀ j w ∂Ω := by
    rw [heq]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    unfold ClassicalSelectedFiniteDensitySequence.limitEntropyHSource
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      change g.timeEntropyH (t,z)*L.density (t,z) = L.density (t,z)*U (t,z-c)
      have h := hU (t,z)
      change U (t,z-c) = g.timeEntropyH (t,z) at h
      rw [h]
      exact mul_comm _ _)
  rw [he]
  simpa only [mul_comm] using hj₀ j hj₁


-- Variance under the tilted factor density. No positivity assumption is
-- needed on its total mass: on the zero fibre the completed mean is zero.
private theorem weighted_centered_square_le
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (f l : X → ℝ) (hf0 : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf : Integrable f ν) (hfl : Integrable (fun x => f x*l x) ν)
    (hfl₂ : Integrable (fun x => f x*(l x)^2) ν) :
    let m := (∫ x, f x*l x ∂ν)/(∫ x, f x ∂ν)
    Integrable (fun x => f x*(l x-m)^2) ν ∧
    (∫ x, f x*(l x-m)^2 ∂ν) ≤ ∫ x, f x*(l x)^2 ∂ν := by
  intro m
  have he : (fun x => f x*(l x-m)^2) =
      fun x => f x*(l x)^2 - (2*m)*(f x*l x)+m^2*f x := by
    funext x
    ring
  rw [he]
  refine ⟨(hfl₂.sub (hfl.const_mul (2*m))).add (hf.const_mul (m^2)), ?_⟩
  have hExpand := integral_add (hfl₂.sub (hfl.const_mul (2*m))) (hf.const_mul (m^2))
  simp only [Pi.sub_apply] at hExpand
  rw [hExpand,integral_sub hfl₂ (hfl.const_mul (2*m)),integral_const_mul,integral_const_mul]
  have hmass : 0 ≤ ∫ x, f x ∂ν := integral_nonneg_of_ae hf0
  by_cases h : (∫ x,f x ∂ν)=0
  · have hm : m = 0 := by simp [m,h]
    simp [hm]
  · have hm : m*(∫ x,f x ∂ν) = ∫ x,f x*l x ∂ν :=
      div_mul_cancel₀ _ h
    nlinarith only [congrArg (fun u : ℝ => m*u) hm, mul_nonneg (sq_nonneg m) hmass]

/-- At fixed outer index, the fourth moment of the log-price derivative of
the actual inner variance goes to zero. This uses the fixed-index Gaussian
envelope only for convergence, without making it uniform in the outer index. -/
private theorem fixed_torus_logX_fourth_tendsto
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2) :
    let d := regularized_coefficients A P n
    let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
    Tendsto (fun j =>
      let k := G.curve.subsequence j
      let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
      ∫ w, (g.timeLogX w)^4*(F.limit k).density w ∂(F.systems k).occupationBase)
      atTop (𝓝 0) := by
  intro d F
  let h := regularized_source_derivatives A P n
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  let W := fun k (w : CoefficientSpace) => (d.classicalLogField (1,0) k w)^4
  have hW (k : ℕ) : Measurable (W k) :=
    (((d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).smooth_timeLogX
      (d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num)
        (clippedInitialLaw μ n))).continuous.pow 4).measurable
  have hG : d.HasClassicalGrowth W := by
    have hg := ((d.classical_log_growth h).1.sq).sq
    convert hg using 1
    funext k w
    dsimp [W]
    ring
  have hlim : ∀ᵐ w ∂Ω, Tendsto (fun k => centeredSourceField W k w) atTop (𝓝 0) := by
    have ht := (originalLogVarianceApproximation_derivative_properties A.T d.ell h.ellX
      d.ell_measurable h.ellX_measurable d.ell_subquadratic h.ellX_growth (1,0) h.ellX_weak).2
    rw [← compactTime_prod_volume] at ht
    filter_upwards [ht] with w hw
    have hw' := hw.pow 4
    change Tendsto _ atTop (𝓝 ((0 : ℝ)^4)) at hw'
    rw [zero_pow (by norm_num : (4 : ℕ) ≠ 0)] at hw'
    apply hw'.congr
    intro k
    unfold centeredSourceField W
    rw [d.classical_log_field_identification]
    simp only [add_sub_cancel_right,Prod.eta]
    rfl
  obtain ⟨_,hj,hconv⟩ := fixed_torus_source_product_limit G hpos W hW hG (fun _ => 0)
    measurable_const hlim
  have htA : Tendsto (fun j =>
      ∫ w, centeredSourceField W (G.curve.subsequence j) w *
        d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
          (G.curve.subsequence j) w ∂Ω) atTop (𝓝 0) := by
    have ht := ae_all_iff.mpr (fun j =>
      d.periodicEntropyFamilyDensity_nonnegative A.T_pos 1 (by norm_num)
        (clippedInitialLaw μ n) (G.curve.subsequence j))
    apply hconv.congr
    intro j
    apply integral_congr_ae
    filter_upwards [ht] with w hw
    rw [zero_mul,sub_zero]
    exact abs_of_nonneg (mul_nonneg (by unfold centeredSourceField W; positivity) (hw j))
  apply htA.congr
  intro j
  let k := G.curve.subsequence j
  let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  let S := F.systems k
  let L := F.limit k
  let U := centeredSourceField W k
  let c : ℝ×ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2)=_
    congr 1 <;> ring
  have hU (w : CoefficientSpace) : U (w.1,w.2-c) = (g.timeLogX w)^4 := by
    rw [hc]
    change W k (w.1,(w.2.1-driftTorusRadius k+driftTorusRadius k,
      w.2.2-driftTorusRadius k+driftTorusRadius k))=_
    rw [sub_add_cancel,sub_add_cancel,Prod.eta]
    rfl
  let I := initial_log_approximation μ hpos
  have hI := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at hI
  have hi : Integrable (fun z : ℝ×ℝ => Real.exp (2*1*z.2^2))
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by simpa only [mul_one] using hI
  obtain ⟨_,_,hBound⟩ := d.classical_actual_uniform_weight_powers A.T_pos 1 (by norm_num)
    (clippedInitialLaw μ n) hi W hW hG 1 (by norm_num)
  have hI₀ : Integrable (fun w => L.density w*U (w.1,w.2-c)) S.occupationBase := by
    have hh := (hBound k S L).1
    change Integrable (fun w => L.density w*|(g.timeLogX w)^4|^(1 : ℝ)) S.occupationBase at hh
    simpa only [hU,Real.rpow_one,abs_of_nonneg (by positivity : 0 ≤ (g.timeLogX _)^4)] using hh
  have he := (S.centered_weighted_integrability_and_integral L U hI₀).2
  change (∫ w, d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
    (clippedInitialLaw μ n) k w * U w ∂Ω) =
    ∫ w, L.density w*U (w.1,w.2-c) ∂S.occupationBase at he
  calc
    _ = ∫ w, d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
        (clippedInitialLaw μ n) k w * U w ∂Ω :=
      integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
    _ = ∫ w, L.density w*U (w.1,w.2-c) ∂S.occupationBase := he
    _ = _ := integral_congr_ae (ae_of_all _ (fun w => by
      change L.density w*U (w.1,w.2-c) = (g.timeLogX w)^4*L.density w
      rw [hU]
      exact mul_comm _ _))


-- Multiplication by a continuous spatial weight on the fixed rectangle
-- preserves integrability of each factor fibre of the weak density.
private theorem weighted_fibre_integrable (L : ℝ) (p F : ℝ → ℝ)
    (hp : IntegrableOn p (Icc 0 L)) (hF : Continuous F) :
    IntegrableOn (fun y => F y*p y) (Icc 0 L) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  exact hp.bdd_mul hF.measurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono hB)

private def raw_Hx_weight {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (L : S.StrongDensityLimit)
    (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.limitCalibratedFlux L.density w * (g.timeLogX (w.1.1,(w.1.2,w.2)))^2

-- The raw squared score dominates the actual conditionally centred source.
private theorem Hx_integral_le_raw {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Amax : ℝ) (hA : ∀ t x, g.a (t,x) ≤ Amax)
    (hiR : Integrable (raw_Hx_weight S L) (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) :
    (∫ w, S.limitEntropyHxDensity L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) ≤
      Amax * ∫ w, raw_Hx_weight S L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
  let μ := activePriceMeasure g.T g.initial.Lx
  let ν := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
  let p := fun w : (ℝ×ℝ)×ℝ => L.density (w.1.1,(w.1.2,w.2))
  have hi := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly L.density
    (L1.integrable_coeFn L.density)
  have hpi := ((integrable_prod_iff hi.aestronglyMeasurable).1 hi).1
  have hp0 : ∀ᵐ tx ∂μ, ∀ᵐ y ∂ν, 0 ≤ p (tx,y) := by
    apply Measure.ae_ae_of_ae_prod (p := fun w => 0 ≤ p w)
    have hle : (activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly) ≤
        (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact (measurePreserving_prodAssoc (activeTimeMeasure g.T)
      (volume.restrict (Icc 0 g.initial.Lx)) ν).quasiMeasurePreserving.ae
      (L.nonnegative.filter_mono (ae_mono hle))
  have ht : ∀ᵐ tx ∂μ, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hxi : Integrable (S.limitEntropyHxDensity L) (μ.prod ν) :=
    (S.actual_entropyHx_density_L1 hg L).1
  have hiR' : Integrable (raw_Hx_weight S L) (μ.prod ν) := hiR
  change (∫ w, S.limitEntropyHxDensity L w ∂μ.prod ν) ≤
    Amax * ∫ w, raw_Hx_weight S L w ∂μ.prod ν
  rw [← integral_const_mul, integral_prod _ hxi, integral_prod _ (hiR'.const_mul Amax)]
  apply integral_mono_ae hxi.integral_prod_left (hiR'.const_mul Amax).integral_prod_left
  filter_upwards [hpi,hp0,ht] with tx hpi hp0 ht
  let V := fun y => g.timeV (tx.1,(tx.2,y))
  let l := fun y => g.timeLogX (tx.1,(tx.2,y))
  let f := fun y => V y*p (tx,y)
  let Z := ∫ y, f y ∂ν
  let m := (∫ y, f y*l y ∂ν)/Z
  let c := g.q tx/Z
  have ht' : tx.1 ∈ Icc 0 g.T := ⟨ht.1.le,ht.2⟩
  have hq : 0 < g.q tx := g.positive_q tx.1 ht' tx.2
  have hV : Continuous V := hg.V.continuous.comp (by fun_prop)
  have hl : Continuous l := (g.smooth_timeLogX hg).continuous.comp (by fun_prop)
  have hf0 : ∀ᵐ y ∂ν, 0 ≤ f y := hp0.mono (fun y hy =>
    mul_nonneg ((g.coeff tx.1).pV (tx.2,y)).le hy)
  have hf : Integrable f ν := weighted_fibre_integrable _ _ _ hpi hV
  have hfl : Integrable (fun y => f y*l y) ν := by
    have hh := weighted_fibre_integrable g.initial.Ly (fun y => p (tx,y))
      (fun y => V y*l y) hpi (hV.mul hl)
    exact hh.congr (ae_of_all _ (fun y => by dsimp [f]; ring))
  have hfl₂ : Integrable (fun y => f y*(l y)^2) ν := by
    have hh := weighted_fibre_integrable g.initial.Ly (fun y => p (tx,y))
      (fun y => V y*(l y)^2) hpi (hV.mul (hl.pow 2))
    exact hh.congr (ae_of_all _ (fun y => by dsimp [f]; ring))
  have hm : S.limitCovarianceMeanField L tx = m := by
    unfold ClassicalSelectedFiniteDensitySequence.limitCovarianceMeanField
      ClassicalSelectedFiniteDensitySequence.limitSourceMoment
    rw [div_div_div_cancel_right₀ hq.ne']
    dsimp [m,Z,f,V,p,l]
    congr 2
    funext y
    ring
  have hF (y : ℝ) : g.limitCalibratedFlux L.density (tx,y) = c*f y := by
    unfold ClassicalPeriodicScalarCurve.limitCalibratedFlux Calibration.flux Calibration.conditionalMoment
      Calibration.moment ClassicalPeriodicScalarCurve.limitAssociatedVariance
      ClassicalPeriodicScalarCurve.limitAssociatedDensity
    change f y / (Z / g.q tx) = _
    rw [div_div_eq_mul_div]
    dsimp [c]
    ring
  have hc : 0 ≤ c := div_nonneg hq.le (integral_nonneg_of_ae hf0)
  have ha : 0 ≤ g.a tx := (g.positive_a tx.1 tx.2).le
  have hVar := weighted_centered_square_le f l hf0 hf hfl hfl₂
  calc
    _ = (g.a tx*c)*(∫ y,f y*(l y-m)^2 ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change g.a tx*(l y-S.limitCovarianceMeanField L tx)^2*g.limitCalibratedFlux L.density (tx,y) =
        g.a tx*c*(f y*(l y-m)^2)
      rw [hm,hF]
      ring
    _ ≤ (g.a tx*c)*(∫ y,f y*(l y)^2 ∂ν) := mul_le_mul_of_nonneg_left hVar.2 (mul_nonneg ha hc)
    _ ≤ (Amax*c)*(∫ y,f y*(l y)^2 ∂ν) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA tx.1 tx.2) hc)
      (integral_nonneg_of_ae (hf0.mono (fun y hy => mul_nonneg hy (sq_nonneg _))))
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change (Amax*c)*(f y*(l y)^2) = Amax*(g.limitCalibratedFlux L.density (tx,y)*(l y)^2)
      rw [hF]
      ring


-- Integrate a nonnegative measurable field from a uniform bound on its
-- time slices, retaining the exact finite horizon factor.
private theorem nonnegative_slice_power_budget {X : Type*} [MeasurableSpace X]
    (T : ℝ) (hT : 0 < T) (ν : Measure X) [SFinite ν]
    (f : ℝ×X → ℝ) (hf : Measurable f) (h₀ : ∀ᵐ w ∂(activeTimeMeasure T).prod ν, 0 ≤ f w)
    (B : ℝ)
    (hB : ∀ᵐ t ∂activeTimeMeasure T,
      Integrable (fun z => f (t,z)) ν ∧ (∫ z, f (t,z) ∂ν) ≤ B) :
    Integrable f ((activeTimeMeasure T).prod ν) ∧
      (∫ w, f w ∂(activeTimeMeasure T).prod ν) ≤ T*B := by
  let l := fun t => ∫ z, f (t,z) ∂ν
  have hl : Measurable l := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hnon := Measure.ae_ae_of_ae_prod h₀
  have hlI : Integrable l (activeTimeMeasure T) := by
    refine (integrable_const B).mono' hl.aestronglyMeasurable ?_
    filter_upwards [hB,hnon] with t ht ht₀
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae ht₀)]
    exact ht.2
  have he : l =ᵐ[activeTimeMeasure T] fun t => ∫ z, ‖f (t,z)‖ ∂ν := by
    filter_upwards [hnon] with t ht
    exact integral_congr_ae (ht.mono (fun _ hz => (Real.norm_of_nonneg hz).symm))
  have hi := (integrable_prod_iff hf.aestronglyMeasurable).2
    ⟨hB.mono (fun _ ht => ht.1),hlI.congr he⟩
  refine ⟨hi,?_⟩
  rw [integral_prod f hi]
  calc
    _ ≤ ∫ _ : ℝ, B ∂activeTimeMeasure T :=
      integral_mono_ae hlI (integrable_const B) (hB.mono (fun _ ht => ht.2))
    _ = _ := by
      simp [activeTimeMeasure,integral_const,measureReal_def,Real.volume_Ioc,hT.le]

private theorem Hx_raw_integral_budget {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (B : ℝ) (hB : 0 ≤ B)
    (hcond : let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
      let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
      ∀ᵐ t ∂activeTimeMeasure g.T,
        let p := fun z => L.density (t,z)
        let V := fun z => g.timeV (t,z)
        let q := fun x => g.q (t,x)
        let M := Calibration.conditionalMoment (ν := ψ) p V q
        Integrable (fun z => (V z/M z.1)^2*p z) (ϕ.prod ψ) ∧
          (∫ z, (V z/M z.1)^2*p z ∂ϕ.prod ψ) ≤ B)
    (hL4 : Integrable (fun w => (g.timeLogX w)^4*L.density w) S.occupationBase) :
    Integrable (raw_Hx_weight S L) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∫ w, raw_Hx_weight S L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) ≤
        (g.T*B)^((1 : ℝ)/2) *
        (∫ w, (g.timeLogX w)^4*L.density w ∂S.occupationBase)^((1 : ℝ)/2) := by
  let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
  let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
  let μ := activePriceMeasure g.T g.initial.Lx
  let Ω := activeJointMeasure g.T g.initial.Lx g.initial.Ly
  let Γ := (activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly)
  let p := g.limitAssociatedDensity L.density
  let V := g.limitAssociatedVariance
  let M := Calibration.conditionalMoment (ν := ψ) p V g.q
  let W := fun w : (ℝ × ℝ) × ℝ => V w/M w.1
  let X := fun w : (ℝ × ℝ) × ℝ => g.timeLogX (w.1.1,(w.1.2,w.2))
  let shift : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving shift Ω Γ :=
    measurePreserving_prodAssoc (activeTimeMeasure g.T) ϕ ψ
  have hp : Measurable p := (Lp.stronglyMeasurable L.density).measurable.comp shift.measurable
  have hV : Measurable V := hg.V.continuous.measurable.comp shift.measurable
  have hW : Measurable W := hV.div ((conditionalMoment_measurable (ν := ψ) p V g.q hp hV
    g.continuous_q.measurable).comp measurable_fst)
  have hX : Measurable X := (g.smooth_timeLogX hg).continuous.measurable.comp shift.measurable
  have hle : Γ ≤ (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hpΓ := L.nonnegative.filter_mono (ae_mono hle)
  have hp0 : ∀ᵐ w ∂Ω, 0 ≤ p w := hmp.quasiMeasurePreserving.ae hpΓ
  have ht : ∀ᵐ tx ∂μ, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hM : ∀ᵐ tx ∂μ, 0 ≤ M tx := by
    have hh := Measure.ae_ae_of_ae_prod (μ := μ) (ν := ψ) (p := fun w => 0 ≤ p w) hp0
    filter_upwards [hh,ht] with tx ht₀ ht
    have hV0 (y : ℝ) : 0 ≤ V (tx,y) := ((g.coeff tx.1).pV (tx.2,y)).le
    apply div_nonneg
    · exact integral_nonneg_of_ae (ht₀.mono (fun y hy => mul_nonneg (hV0 y) hy))
    · exact (g.positive_q tx.1 ⟨ht.1.le,ht.2⟩ tx.2).le
  have hW0 : ∀ᵐ w ∂Ω, 0 ≤ W w :=
    (Measure.quasiMeasurePreserving_fst.ae hM).mono (fun w hw =>
      div_nonneg ((g.coeff w.1.1).pV (w.1.2,w.2)).le hw)
  let R := fun w : ℝ×(ℝ×ℝ) => (W (shift.symm w))^2*L.density w
  have hR : Measurable R :=
    ((hW.comp shift.symm.measurable).pow_const 2).mul (Lp.stronglyMeasurable L.density).measurable
  have hR0 : ∀ᵐ w ∂Γ, 0 ≤ R w :=
    hpΓ.mono (fun w hw => mul_nonneg (sq_nonneg _) hw)
  have hRbd := nonnegative_slice_power_budget g.T g.input.hT (rectangleMeasure g.initial.Lx g.initial.Ly)
    R hR hR0 B hcond
  have hiW : Integrable (fun w => p w*(W w)^2) Ω :=
    (hmp.integrable_comp_of_integrable hRbd.1).congr (ae_of_all _ (fun w => by
      dsimp [R]
      rw [shift.symm_apply_apply]
      exact mul_comm _ _))
  have hIW : (∫ w, p w*(W w)^2 ∂Ω) ≤ g.T*B := by
    have hh := hmp.integral_comp shift.measurableEmbedding R
    apply le_trans _ hRbd.2
    rw [← hh]
    exact le_of_eq (integral_congr_ae (ae_of_all _ (fun w => by
      dsimp [R]
      rw [shift.symm_apply_apply]
      exact mul_comm _ _)))
  have htEq : activeTimeMeasure g.T = compactTimeMeasure g.T := restrict_Ioc_eq_restrict_Icc
  have hEq : Γ = S.occupationBase := by
    dsimp [Γ,ClassicalSelectedFiniteDensitySequence.occupationBase]
    rw [htEq]
  have hiX : Integrable (fun w => p w*(X w)^4) Ω :=
    (hmp.integrable_comp_of_integrable (hEq.symm ▸ hL4)).congr (ae_of_all _ (fun _ => mul_comm _ _))
  have hIX : (∫ w, p w*(X w)^4 ∂Ω) =
      ∫ w, (g.timeLogX w)^4*L.density w ∂S.occupationBase := by
    rw [← hEq, ← hmp.integral_comp shift.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  obtain ⟨hraw,hbd⟩ := Hx_weighted_square_bound p W X hp hW hX hp0 hW0 hiW hiX
  have hEqR (w : (ℝ × ℝ) × ℝ) :
      p w*(W w*(X w)^2) = raw_Hx_weight S L w := by
    unfold raw_Hx_weight ClassicalPeriodicScalarCurve.limitCalibratedFlux Calibration.flux
    change p w*(W w*(X w)^2) = V w*p w/M w.1*(X w)^2
    dsimp [W]
    ring
  refine ⟨hraw.congr (ae_of_all _ hEqR),?_⟩
  rw [← integral_congr_ae (ae_of_all _ hEqR),← hIX]
  exact hbd.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg_of_ae (hp0.mono (fun w hw => mul_nonneg hw (sq_nonneg _))))
      hIW (by norm_num))
    (Real.rpow_nonneg (integral_nonneg_of_ae (hp0.mono (fun w hw =>
      mul_nonneg hw (by positivity : 0 ≤ (X w)^4)))) _))


private theorem rectangular_continuous_weight_integrable {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (L : S.StrongDensityLimit)
    (F : ℝ×(ℝ×ℝ) → ℝ) (hF : Continuous F) :
    Integrable (fun w => F w*L.density w) S.occupationBase := by
  let R := Icc 0 g.T ×ˢ (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)
  have hR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hRmeas : MeasurableSet R := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hΩ : S.occupationBase = (volume : Measure (ℝ×(ℝ×ℝ))).restrict R := by
    change (volume.restrict (Icc 0 g.T)).prod
      ((volume.restrict (Icc 0 g.initial.Lx)).prod (volume.restrict (Icc 0 g.initial.Ly))) = _
    rw [Measure.prod_restrict,Measure.prod_restrict]
    rfl
  obtain ⟨B,hB⟩ := hR.exists_bound_of_continuousOn hF.continuousOn
  have hp := (L1.integrable_coeFn L.density).mono_measure S.occupationBase_le
  apply hp.bdd_mul hF.measurable.aestronglyMeasurable
  rw [hΩ]
  exact (ae_restrict_mem hRmeas).mono hB

private theorem entropyHx_time_integral_eq_joint {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) :
    (∫ t, S.limitEntropyHxSource L t ∂activeTimeMeasure g.T) =
      ∫ w, S.limitEntropyHxDensity L w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
  let φ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
  let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
  let Γ := (activeTimeMeasure g.T).prod (φ.prod ψ)
  let Ω := activeJointMeasure g.T g.initial.Lx g.initial.Ly
  let f := S.limitEntropyHxDensity L
  let shift : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
  have hs : MeasurePreserving shift Ω Γ :=
    measurePreserving_prodAssoc (activeTimeMeasure g.T) φ ψ
  have hi : Integrable f Ω := (S.actual_entropyHx_density_L1 hg L).1
  have hi' : Integrable (f ∘ shift.symm) Γ := hs.symm.integrable_comp_of_integrable hi
  calc
    _ = ∫ w, (f ∘ shift.symm) w ∂Γ := (integral_prod _ hi').symm
    _ = _ := hs.symm.integral_comp shift.symm.measurableEmbedding f

/-- At fixed outer index, the time integral of the actual price-derivative
source vanishes along the same inner subsequence. -/
theorem cir_torus_Hx_tendsto
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2) :
    let d := regularized_coefficients A P n
    let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
    Tendsto (fun j =>
      let k := G.curve.subsequence j
      ∫ t, (F.systems k).limitEntropyHxSource (F.limit k) t ∂activeTimeMeasure A.T)
      atTop (𝓝 0) := by
  intro d F
  let I := initial_log_approximation μ hpos
  have hI := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at hI
  have hi : Integrable (fun z : ℝ×ℝ => Real.exp (2*1*z.2^2))
      (clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by simpa only [mul_one] using hI
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  obtain ⟨B,hB,h⟩ := d.classical_actual_uniform_conditional_budgets A.T_pos 1
    (by norm_num) (clippedInitialLaw μ n) hi 2 2 2 (by norm_num) hconj
  let M := A.amax*(A.T*B)^((1 : ℝ)/2)
  have hAmax : 0 ≤ A.amax := A.amin_pos.le.trans A.amin_le_amax
  have hT4 := fixed_torus_logX_fourth_tendsto G hpos
  let F4 := fun j =>
    let k := G.curve.subsequence j
    let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
    ∫ w, (g.timeLogX w)^4*(F.limit k).density w ∂(F.systems k).occupationBase
  have hc : Continuous (fun x : ℝ => x^((1 : ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have hlim : Tendsto (fun j => M*(F4 j)^((1 : ℝ)/2)) atTop (𝓝 0) := by
    have hh : Tendsto ((fun x : ℝ => x^((1 : ℝ)/2)) ∘ F4) atTop
        (𝓝 ((0 : ℝ)^((1 : ℝ)/2))) := hc.continuousAt.tendsto.comp hT4
    rw [Real.zero_rpow (by norm_num : (1 : ℝ)/2 ≠ 0)] at hh
    have hu := hh.const_mul M
    rw [mul_zero] at hu
    exact hu
  refine squeeze_zero (fun j => ?_) (fun j => ?_) hlim
  · let k := G.curve.subsequence j
    let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
    let S := F.systems k
    let L := F.limit k
    let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
    change 0 ≤ ∫ t, S.limitEntropyHxSource L t ∂activeTimeMeasure g.T
    exact integral_nonneg_of_ae ((S.actual_entropy_sources_nonnegative hg L).mono
      (fun _ ht => ht.2.2.1))
  · let k := G.curve.subsequence j
    let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
    let S := F.systems k
    let L := F.limit k
    let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
    have hi4 := rectangular_continuous_weight_integrable S L _ ((g.smooth_timeLogX hg).continuous.pow 4)
    have hw := Hx_raw_integral_budget S hg L B hB (by
      dsimp only
      filter_upwards [h k S L] with t ht
      exact ⟨by simpa only [Real.rpow_two] using ht.1,
        by simpa only [Real.rpow_two] using ht.2.2.1⟩) hi4
    obtain ⟨hiR,hR⟩ := hw
    have ha (t x : ℝ) : g.a (t,x) ≤ A.amax := by
      have he : g.a=(fun z => originalLocalVarianceApproximation A.T A.amin k A.a
          (z.1,z.2-driftTorusRadius k)) :=
        (d.scalarWeakInput_identification A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).1
      rw [he]
      exact ((originalLocalVarianceApproximation_properties A.T A.amin A.amax A.K
        A.amin_pos A.amin_le_amax A.K_nonneg A.a A.D A.DD A.measurable_a
        A.measurable_D A.measurable_DD A.bounds A.derivative_bounds A.weak).2.2.1 k _).2
    change (∫ t, S.limitEntropyHxSource L t ∂activeTimeMeasure g.T) ≤ _
    rw [entropyHx_time_integral_eq_joint S hg L]
    exact (Hx_integral_le_raw S hg L A.amax ha hiR).trans (by
      have hh := mul_le_mul_of_nonneg_left hR hAmax
      rw [← mul_assoc] at hh
      exact hh)

/-- Uniform entropy inputs for the selected periodic laws. The inner
threshold may depend on the outer approximation and the time cutoff. -/
theorem periodic_moment_and_source_budgets
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ C Q R : ℝ, 0 ≤ C ∧ 0 < Q ∧ 0 ≤ R ∧ ∀ n : ℕ,
      let c := (G n).curve
      let d := regularized_coefficients A P n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := c.subsequence j
        let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
        let S := F.systems k
        let L := F.limit k
        (∀ᵐ t ∂activeTimeMeasure A.T, -C ≤ S.limitConditionalEntropy L t) ∧
        (∀ᵐ t ∂activeTimeMeasure A.T,
          (∫ z, L.density (t,z)/(g.timeEta (t,z.2))^2
            ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ Q) ∧
        (∫ t in (δ/2)..A.T, |S.limitEntropySource L t|) ≤ R := by
  intro G
  let s := δ/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsT : s < A.T := by dsimp [s]; linarith
  obtain ⟨C,hC,hc⟩ := cir_torus_entropy_lower_tail A P μ hpos hprice hpositive hinverse
  obtain ⟨Q,hQ,hq⟩ := cir_torus_rectangle_inverse_factor_budget A P μ hpos hprice hpositive hinverse
  obtain ⟨H,hH,hHtail⟩ := cir_torus_H_budget_tail A P μ hpos hprice hpositive hinverse
  obtain ⟨J,hJ,hJtail⟩ := cir_torus_J_budget_tail A P μ hpos hprice hpositive hinverse s hs hsT
  let R := (2*H+(A.T-s)*J/2+1/2)/(1-|P.rho|)
  have hgap : 0 < 1-|P.rho| := sub_pos.mpr P.rho_bound
  have hRJ : 0 ≤ (A.T-s)*J := mul_nonneg (sub_nonneg.mpr hsT.le) hJ
  refine ⟨C,Q,R,hC,hQ,by dsimp [R]; positivity,?_⟩
  intro n c d F
  obtain ⟨jc,hjc⟩ := hc n
  obtain ⟨jq,hjq⟩ := hq n
  obtain ⟨jH,hjH⟩ := hHtail n
  obtain ⟨jJ,hjJ⟩ := hJtail n
  have hXt := cir_torus_Hx_tendsto (G n) hpos
  have hXe := eventual_integral_upper _ 0 0 le_rfl hXt
  obtain ⟨jX,hjX⟩ := eventually_atTop.1 hXe
  let j₀ := max (max jc jq) (max jH (max jJ jX))
  refine ⟨j₀,?_⟩
  intro j hj k g S L
  have hc' : jc ≤ j := (le_max_left jc jq).trans ((le_max_left _ _).trans hj)
  have hq' : jq ≤ j := (le_max_right jc jq).trans ((le_max_left _ _).trans hj)
  have hH' : jH ≤ j := (le_max_left jH _).trans ((le_max_right _ _).trans hj)
  have hJJ : max jJ jX ≤ j := (le_max_right jH _).trans ((le_max_right _ _).trans hj)
  have hJ' : jJ ≤ j := (le_max_left jJ jX).trans hJJ
  have hX' : jX ≤ j := (le_max_right jJ jX).trans hJJ
  have he : activeTimeMeasure A.T = compactTimeMeasure A.T := restrict_Ioc_eq_restrict_Icc
  refine ⟨he.symm ▸ hjc j hc', he.symm ▸ hjq j hq',?_⟩
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have hTg : g.T = A.T := rfl
  have hgρ : g.rhoStar = |P.rho| := rfl
  have hsTg : s < g.T := hTg ▸ hsT
  have hsub : Ioc s g.T ⊆ Ioc 0 g.T := fun t ht => ⟨hs.trans ht.1,ht.2⟩
  have hnon := S.actual_entropy_sources_nonnegative hg L
  have hHbound : (∫ t in s..g.T,S.limitEntropyHSource L t) ≤ H := by
    rw [intervalIntegral.integral_of_le hsTg.le]
    apply le_trans (setIntegral_mono_set
      ((S.actual_entropyH_source_time_L1 hg L).1.restrict (s:=Ioc 0 g.T))
      (hnon.mono (fun _ ht => ht.1)) (Eventually.of_forall hsub))
    change (∫ t, S.limitEntropyHSource L t ∂activeTimeMeasure g.T) ≤ H
    rw [hTg,he]
    exact hjH j hH'
  have hJbound : (∫ t in s..g.T,S.limitEntropyJSource L t) ≤ (A.T-s)*J := by
    have hi := active_time_intervalIntegrable (S.actual_entropyJ_source_time_L1 hg L).1
      s g.T hs hsTg.le le_rfl
    have hjb : ∀ᵐ t ∂volume.restrict (Ioc s g.T), S.limitEntropyJSource L t ≤ J := by
      rw [hTg]
      exact hjJ j hJ'
    rw [restrict_Ioc_eq_restrict_Icc] at hjb
    have hb := intervalIntegral.integral_mono_ae_restrict hsTg.le hi
      (intervalIntegrable_const (c := J)) hjb
    simpa only [intervalIntegral.integral_const,smul_eq_mul,hTg] using hb
  have hXbound : (∫ t in s..g.T,S.limitEntropyHxSource L t) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hsTg.le]
    apply le_trans (setIntegral_mono_set (S.actual_entropyHx_source_time_L1 hg L).1
      (hnon.mono (fun _ ht => ht.2.2.1)) (Eventually.of_forall hsub))
    have hx := hjX j hX'
    rw [zero_add] at hx
    exact hx
  have htotal := actual_integrated_source_budget S hg L s H ((A.T-s)*J) 1
    hs hsTg hHbound hJbound hXbound
  rw [hTg,hgρ] at htotal
  exact htotal

end
end LSV.Heston
