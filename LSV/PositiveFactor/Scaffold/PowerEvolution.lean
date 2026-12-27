/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentEvolution
import LSV.PositiveFactor.Scaffold.FixedCurveMoments
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Generic fixed-index tools for the positive-factor branch. Adapted from the
existing Heston proofs; no modifications to their declarations. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

private theorem lifted_factor_partials (f g : ℝ → ℝ)
    (h : ∀ z, HasDerivAt f (g z) z) :
    partialX (fun w : ℝ × ℝ => f w.2) = 0 ∧
    partialY (fun w : ℝ × ℝ => f w.2) = fun w => g w.2 := by
  have hd (w : ℝ × ℝ) :=
    ((h w.2).hasFDerivAt.comp w hasFDerivAt_snd).fderiv
  constructor
  · funext w
    change fderiv ℝ (f ∘ Prod.snd) w (1, 0) = 0
    rw [hd]
    simp
  · funext w
    change fderiv ℝ (f ∘ Prod.snd) w (0, 1) = _
    rw [hd]
    simp

private theorem scalar_jet_lift (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin 6) (z : ℝ × ℝ) :
    spatialTestJet (fun w : ℝ × ℝ => f w.2) i z =
      (![f z.2, 0, deriv f z.2, 0, 0, deriv (deriv f) z.2] : Fin 6 → ℝ) i := by
  obtain ⟨hX, hY⟩ := lifted_factor_partials _ _
    (fun z => (hf.differentiable (by simp) z).hasDerivAt)
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hYY := (lifted_factor_partials _ _
    (fun z => (hf'.differentiable (by simp) z).hasDerivAt)).2
  fin_cases i <;> simp [spatialTestJet, hX, hY, hYY, partialX, partialY]

private def logFactorGenerator (d : OriginalLSVCoefficientValues)
    (f : ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  d.b (w.1,w.2.2) * deriv f w.2.2 +
    d.eta (w.1,w.2.2) ^ 2 / 2 * deriv (deriv f) w.2.2

private theorem logFactorGenerator_measurable (d : OriginalLSVCoefficientValues)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Measurable (logFactorGenerator d f) := by
  have h : Measurable (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := hf'.deriv'
  exact ((d.b_measurable.comp h).mul (hf'.continuous.measurable.comp measurable_snd.snd)).add
    ((((d.eta_measurable.comp h).pow_const 2).div_const 2).mul
      (hf''.continuous.measurable.comp measurable_snd.snd))

private theorem logFactorGenerator_eq (d : OriginalLSVCoefficientValues) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) :
    d.wholeSpaceGenerator p (fun z => f z.2) w = logFactorGenerator d f w := by
  obtain ⟨hX, hY⟩ := lifted_factor_partials _ _
    (fun z => (hf.differentiable (by simp) z).hasDerivAt)
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hYY := (lifted_factor_partials _ _
    (fun z => (hf'.differentiable (by simp) z).hasDerivAt)).2
  unfold OriginalLSVCoefficientValues.wholeSpaceGenerator logFactorGenerator
  rw [hX, hY, hYY]
  simp [partialX, partialY]
  ring

private theorem factor_compact_test_evolution
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT lam hlam μ)
    (H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes Q)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (t : ℝ) (ht : t ∈ Icc 0 d.T) :
    (∫ z, f z.2 ∂(Q.law t : Measure (ℝ × ℝ))) =
      (∫ z, f z.2 ∂(μ : Measure (ℝ × ℝ))) +
      ∫ s in 0..t, ∫ z,
        logFactorGenerator (d) f (s,z)
        ∂(Q.law s : Measure (ℝ × ℝ)) := by
  let C := Q
  let φ := fun z : ℝ × ℝ => f z.2
  have hφ : ContDiff ℝ ∞ φ := hf.comp contDiff_snd
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := hf'.deriv'
  obtain ⟨B₀, hB₀⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨B₁, hB₁⟩ := hf'.continuous.bounded_above_of_compact_support hfc.deriv
  obtain ⟨B₂, hB₂⟩ := hf''.continuous.bounded_above_of_compact_support hfc.deriv.deriv
  let B := |B₀| + |B₁| + |B₂|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hj (i : Fin 6) (z : ℝ × ℝ) : |spatialTestJet φ i z| ≤ B := by
    change |spatialTestJet (fun w : ℝ × ℝ => f w.2) i z| ≤ B
    rw [scalar_jet_lift f hf]
    have h0 := (hB₀ z.2).trans (le_abs_self B₀)
    simp only [Real.norm_eq_abs] at h0
    have h1 := (hB₁ z.2).trans (le_abs_self B₁)
    simp only [Real.norm_eq_abs] at h1
    have h2 := (hB₂ z.2).trans (le_abs_self B₂)
    simp only [Real.norm_eq_abs] at h2
    fin_cases i <;> simp [B] <;> linarith [abs_nonneg B₀, abs_nonneg B₁, abs_nonneg B₂]
  have he := C.law_equation_bounded H φ hφ B hB hj t ht
  change _ = _ + ∫ s in 0..t, ∫ z, d.wholeSpaceGenerator C.density (fun w => f w.2) (s,z)
      ∂(C.law s : Measure (ℝ × ℝ)) at he
  simp_rw [logFactorGenerator_eq d f hf] at he
  exact he

private theorem log_exp_derivatives (c : ℝ) :
    deriv (fun z : ℝ => Real.exp (c * z)) = (fun z => c * Real.exp (c * z)) ∧
    deriv (deriv (fun z : ℝ => Real.exp (c * z))) = (fun z => c ^ 2 * Real.exp (c * z)) := by
  have h (z : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (c * u))
      (Real.exp (c * z) * c) z := by
    simpa using ((hasDerivAt_id z).const_mul c).exp
  have h1 : deriv (fun z : ℝ => Real.exp (c * z)) = fun z => c * Real.exp (c * z) :=
    funext fun z => (h z).deriv.trans (mul_comm _ _)
  refine ⟨h1, ?_⟩
  rw [h1]
  funext z
  rw [((h z).const_mul c).deriv]
  ring

private theorem exponential_cutoff_jets (c : ℝ) :
    let f := fun z : ℝ => Real.exp (c * z)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j z,
      |scalarCutoffTest j f z| ≤ f z ∧
      |deriv (scalarCutoffTest j f) z| ≤ B * f z ∧
      |deriv (deriv (scalarCutoffTest j f)) z| ≤ B * f z := by
  intro f
  obtain ⟨h1,h2⟩ := log_exp_derivatives c
  obtain ⟨B₁, B₂, hB₁, hB₂, hχ⟩ := scalarTightnessCutoff_derivative_budgets
  let B := B₁ + |c| + B₂ + 2 * B₁ * |c| + c ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  refine ⟨B, hB, ?_⟩
  intro j z
  have h0 : |coefficientFactorCutoff j z| ≤ 1 := by
    rw [abs_of_nonneg (coefficientFactorCutoff j).nonneg]
    exact (coefficientFactorCutoff j).le_one
  have hj₁ : |deriv (coefficientFactorCutoff j) z| ≤ B₁ :=
    (hχ j z).1.trans (div_le_self hB₁ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hj₂ : |deriv (deriv (coefficientFactorCutoff j)) z| ≤ B₂ :=
    (hχ j z).2.trans (div_le_self hB₂ (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
  have he : 0 ≤ f z := (Real.exp_pos _).le
  have ha₁ : |deriv f z| = |c| * f z := by
    change |deriv (fun z : ℝ => Real.exp (c*z)) z| = _
    rw [h1]
    simp only [abs_mul, f, abs_of_nonneg (Real.exp_pos _).le]
  have ha₂ : |deriv (deriv f) z| = c ^ 2 * f z := by
    change |deriv (deriv (fun z : ℝ => Real.exp (c*z))) z| = _
    rw [h2]
    simp only [abs_mul, f, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (Real.exp_pos _).le]
  refine ⟨?_, ?_, ?_⟩
  · change |coefficientFactorCutoff j z * f z| ≤ f z
    rw [abs_mul, abs_of_nonneg he]
    exact mul_le_of_le_one_left he h0
  · rw [scalarCutoffTest_deriv j f hf]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg he, ha₁]
    have hh := add_le_add (mul_le_mul_of_nonneg_right hj₁ he)
      (mul_le_of_le_one_left (mul_nonneg (abs_nonneg c) he) h0)
    apply hh.trans
    have hle : B₁ + |c| ≤ B := by dsimp [B]; nlinarith [mul_nonneg hB₁ (abs_nonneg c)]
    linarith only [mul_le_mul_of_nonneg_right hle he]
  · rw [scalarCutoffTest_second_deriv j f hf]
    apply (abs_add_le ..).trans
    have hj₁' : 2 * |deriv (coefficientFactorCutoff j) z| ≤ 2 * B₁ :=
      mul_le_mul_of_nonneg_left hj₁ (by norm_num)
    calc
      _ ≤ (B₂ * f z + 2 * B₁ * (|c| * f z)) + c ^ 2 * f z := by
        apply add_le_add
        · apply (abs_add_le ..).trans
          simp only [abs_mul, abs_of_nonneg he, ha₁, show |(2 : ℝ)| = 2 by norm_num]
          exact add_le_add (mul_le_mul_of_nonneg_right hj₂ he)
            (mul_le_mul_of_nonneg_right hj₁' (mul_nonneg (abs_nonneg c) he))
        · rw [abs_mul, ha₂]
          exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) he) h0
      _ ≤ B * f z := by
        have hle : B₂ + 2 * B₁ * |c| + c ^ 2 ≤ B := by
          dsimp [B]
          linarith [abs_nonneg c]
        linarith only [mul_le_mul_of_nonneg_right hle he]

/-- Actual exponential test evolution at a fixed approximation index. The
only extra envelope is the pointwise log drift estimate from P1/P2. No
uniform-in-index Gaussian bound is used. -/
theorem curve_log_power_evolution
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (Q : d.WholeSpaceDensityCurve hT lam hlam μ)
    (H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes Q)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2)) (μ : Measure (ℝ × ℝ)))
    (K₀ K₁ : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hDrift : ∀ t ∈ Icc 0 d.T, ∀ z : ℝ,
      |d.b (t,z)| ≤ K₀ + K₁ * Real.exp (-z))
    (c t : ℝ) (ht : t ∈ Icc 0 d.T) :
    let source := fun w : ℝ × (ℝ × ℝ) =>
      (d.b (w.1,w.2.2) * c + d.eta (w.1,w.2.2)^2/2*c^2) * Real.exp (c*w.2.2)
    Integrable source ((volume.restrict (Ioc 0 t)) ⊗ₘ
      narrowContinuousKernel Q.law Q.continuous) ∧
    (∫ z, Real.exp (c*z.2) ∂(Q.law t : Measure (ℝ × ℝ))) =
      (∫ z, Real.exp (c*z.2) ∂(μ : Measure (ℝ × ℝ))) +
      ∫ s in 0..t, ∫ z, source (s,z) ∂(Q.law s : Measure (ℝ × ℝ)) := by
  intro source
  let C := Q
  let f := fun z : ℝ => Real.exp (c * z)
  let g := fun j : ℕ => scalarCutoffTest j f
  let K := narrowContinuousKernel C.law C.continuous
  let Ω := (volume.restrict (Ioc 0 t)) ⊗ₘ K
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hg (j : ℕ) := scalarCutoffTest_smooth_compact j f hf
  obtain ⟨B, hB, hcut⟩ := exponential_cutoff_jets c
  obtain ⟨h₁, h₂⟩ := log_exp_derivatives c
  have h₁' : deriv f = fun z => c * f z := h₁
  have h₂' : deriv (deriv f) = fun z => c ^ 2 * f z := h₂
  let M := B + |c| + c ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf0 : ∀ z, 0 ≤ f z := fun _ => (Real.exp_pos _).le
  have hBM : B ≤ M := by dsimp [M]; linarith [abs_nonneg c, sq_nonneg c]
  have hfj (j : ℕ) (z : ℝ) :
      |deriv (g j) z| ≤ M * f z ∧ |deriv (deriv (g j)) z| ≤ M * f z :=
    ⟨((hcut j z).2.1).trans (mul_le_mul_of_nonneg_right hBM (hf0 z)),
     ((hcut j z).2.2).trans (mul_le_mul_of_nonneg_right hBM (hf0 z))⟩
  have hfLim (z : ℝ) : |deriv f z| ≤ M * f z ∧ |deriv (deriv f) z| ≤ M * f z := by
    rw [h₂', h₁', abs_mul, abs_mul, abs_of_nonneg (hf0 z), abs_of_nonneg (sq_nonneg c)]
    exact ⟨mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [sq_nonneg c]) (hf0 z),
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [abs_nonneg c]) (hf0 z)⟩
  let E := d.etaMax ^ 2
  have hdom (v : ℝ → ℝ)
      (hv : ∀ z, |deriv v z| ≤ M * f z ∧ |deriv (deriv v) z| ≤ M * f z)
      (w : ℝ × (ℝ × ℝ)) (hw : w.1 ∈ Icc 0 d.T) :
      ‖logFactorGenerator d v w‖ ≤
        (K₀ + E / 2) * M * f w.2.2 +
          K₁ * M * Real.exp ((c - 1) * w.2.2) := by
    let z := w.2.2
    let b := d.b (w.1,z)
    let e := d.eta (w.1,z)
    have hBnd : |b| ≤ K₀ + K₁ * Real.exp (-z) := hDrift w.1 hw z
    have he : e ^ 2 ≤ E := pow_le_pow_left₀
      (d.eta_bounds w.1 hw z).1.le (d.eta_bounds w.1 hw z).2 2
    change ‖b * deriv v z + e ^ 2 / 2 * deriv (deriv v) z‖ ≤ _
    rw [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ e ^ 2 / 2 by positivity)]
    calc
      _ ≤ (K₀ + K₁ * Real.exp (-z)) * (M * f z) +
          E / 2 * (M * f z) :=
        add_le_add (mul_le_mul hBnd (hv z).1 (abs_nonneg _) (by positivity))
          (mul_le_mul (div_le_div_of_nonneg_right he (by norm_num)) (hv z).2
            (abs_nonneg _) (by dsimp [E]; positivity))
      _ = _ := by
        change _ = (K₀ + E / 2) * M * f z +
          K₁ * M * Real.exp ((c - 1) * z)
        have hprod : Real.exp ((c - 1) * z) = f z * Real.exp (-z) := by
          rw [show (c - 1) * z = c * z + -z by ring, Real.exp_add]
        rw [hprod]
        ring
  have htime : volume.restrict (Ioc 0 t) ≤ compactTimeMeasure d.T := by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hΩ : Ω ≤ (compactTimeMeasure d.T) ⊗ₘ K := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.compProd_apply hE, Measure.compProd_apply hE]
    exact lintegral_mono' htime le_rfl
  let D := fun w : ℝ × (ℝ × ℝ) =>
    (K₀ + E / 2) * M * f w.2.2 + K₁ * M * Real.exp ((c - 1) * w.2.2)
  have hD : Integrable D Ω := by
    have i₁ := (curve_factor_exponential_occupation Q hlampos hi₀ c).mono_measure hΩ
    have i₂ := (curve_factor_exponential_occupation Q hlampos hi₀ (c - 1)).mono_measure hΩ
    exact (i₁.const_mul ((K₀ + E / 2) * M)).add (i₂.const_mul (K₁ * M))
  have hmem : ∀ᵐ w ∂Ω, w.1 ∈ Icc 0 d.T := by
    apply Measure.ae_compProd_of_ae_fst _ measurableSet_Icc
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t' ht'
    exact ⟨ht'.1.le,ht'.2.trans ht.2⟩
  have hm (j : ℕ) : AEStronglyMeasurable (logFactorGenerator d (g j)) Ω :=
    (logFactorGenerator_measurable d (g j) (hg j).1).aestronglyMeasurable
  have hi (j : ℕ) : Integrable (logFactorGenerator d (g j)) Ω :=
    hD.mono' (hm j) (hmem.mono (hdom (g j) (hfj j)))
  have hiLimit : Integrable (logFactorGenerator d f) Ω :=
    hD.mono' (logFactorGenerator_measurable d f hf).aestronglyMeasurable
      (hmem.mono (hdom f hfLim))
  have hGen : Tendsto (fun j => ∫ w, logFactorGenerator d (g j) w ∂Ω) atTop
      (𝓝 (∫ w, logFactorGenerator d f w ∂Ω)) := by
    apply tendsto_integral_of_dominated_convergence D hm hD
    · exact fun j => hmem.mono (hdom (g j) (hfj j))
    · refine ae_of_all _ (fun w => ?_)
      obtain ⟨_, hj₁, hj₂⟩ := scalarCutoffTest_jet_tendsto f w.2.2
      exact (tendsto_const_nhds.mul hj₁).add (tendsto_const_nhds.mul hj₂)
  obtain ⟨_, _, hMoment⟩ := curve_factor_exponential_moment Q hlampos hi₀ c
  have hVal (s : ℝ) (hs : s ∈ Icc 0 d.T) :
      Tendsto (fun j => ∫ z, g j z.2 ∂(C.law s : Measure (ℝ × ℝ))) atTop
        (𝓝 (∫ z, f z.2 ∂(C.law s : Measure (ℝ × ℝ)))) := by
    apply tendsto_integral_of_dominated_convergence (fun z : ℝ × ℝ => f z.2)
      (fun j => ((hg j).1.continuous.comp continuous_snd).aestronglyMeasurable)
      (hMoment s hs).1
    · refine fun j => ae_of_all _ (fun z => ?_)
      simpa only [Real.norm_eq_abs, Function.comp_apply, g, f] using (hcut j z.2).1
    · exact ae_of_all _ (fun z => (scalarCutoffTest_jet_tendsto f z.2).1)
  have hId (j : ℕ) :
      (∫ z, g j z.2 ∂(C.law t : Measure (ℝ × ℝ))) =
        (∫ z, g j z.2 ∂(C.law 0 : Measure (ℝ × ℝ))) +
        ∫ w, logFactorGenerator d (g j) w ∂Ω := by
    have hh := factor_compact_test_evolution Q H (g j) (hg j).1 (hg j).2 t ht
    rw [intervalIntegral.integral_of_le ht.1] at hh
    rw [C.initial, Measure.integral_compProd (hi j)]
    exact hh
  have hLim := tendsto_nhds_unique (hVal t ht)
    (((hVal 0 ⟨le_rfl, hT.le⟩).add hGen).congr (fun j => (hId j).symm))
  have hGeneratorValue : logFactorGenerator d f = source := by
    funext w
    unfold logFactorGenerator
    rw [h₂', h₁']
    change _ = (d.b (w.1,w.2.2) * c + d.eta (w.1,w.2.2) ^ 2 / 2 * c ^ 2) * f w.2.2
    ring
  rw [← hGeneratorValue]
  refine ⟨hiLimit, ?_⟩
  rw [C.initial, Measure.integral_compProd hiLimit] at hLim
  rw [intervalIntegral.integral_of_le ht.1]
  exact hLim

end
end LSV.PositiveFactor.Scaffold
