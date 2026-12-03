import LSV.Heston.Steps.A3
import LSV.Heston.Steps.B4
import LSV.Heston.Steps.B5
import LSV.Heston.Preparation.PeriodicMomentTransfer
import LSV.Heston.Preparation.EntropySourceAlgebra
import LSV.Heston.Preparation.EntropyTransfer
import LSV.Classical.ActualJMomentBound
import LSV.OriginalConstructedScalarScores

/-! Estimates along the actual inner periodic subsequences. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private theorem fixed_torus_moment_tail
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (r M : ℝ) (hb : ∀ t ∈ Icc 0 A.T,
      (∫ z, Real.exp (r*z.2) ∂(G.curve.law t : Measure (ℝ × ℝ))) ≤ M) :
    let Q := G.curve
    let d := regularized_coefficients A P n
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t : Icc (0 : ℝ) A.T,
      let L := d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num)
        (clippedInitialLaw μ n) (Q.subsequence j) t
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
  let a := fun j (t : Icc (0:ℝ) A.T) =>
    d.periodicEntropyFamilyLaw A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) (Q.subsequence j) t
  let b := fun t : Icc (0:ℝ) A.T => Q.law t
  have hgauss (t : Icc (0:ℝ) A.T) :
      Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (b t : Measure (ℝ×ℝ)) ∧
      (∫ z, Real.exp (κ*z.2^2) ∂(b t : Measure (ℝ×ℝ))) ≤ B := by
    have hc : Tendsto (fun j => a j t) atTop (𝓝 (b t)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
        (fun f => (Q.law_limit f).tendsto_at t)
    exact probability_continuous_nonnegative_moment_bound (b t) _ hc
      (fun z : ℝ×ℝ => Real.exp (κ*z.2^2)) (by fun_prop) (fun _ => (Real.exp_pos _).le) B hB
      (fun j => hbudget j t)
  obtain ⟨j₀,hj⟩ := uniform_exponential_moment_transfer a b r κ B M hκ hB
    (fun j t => (hbudget j t).1) (fun t => (hgauss t).1)
    (fun j t => (hbudget j t).2) (fun t => (hgauss t).2)
    (fun t => hb t t.2) Q.law_limit
  refine ⟨j₀, fun j h jtime => ⟨?_, hj j h jtime⟩⟩
  exact ((gaussian_exp_L2 (a j jtime : Measure (ℝ×ℝ)) r κ B hκ
    (hbudget j jtime).1 (hbudget j jtime).2).1).integrable (by norm_num)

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
  exact ⟨M+1, add_nonneg hM zero_le_one, fun n => fixed_torus_moment_tail (G n) hpos r M (h n)⟩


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
  have hHm : Measurable H := by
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

end
end LSV.Heston
