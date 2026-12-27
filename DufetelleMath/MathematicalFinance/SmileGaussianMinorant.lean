/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ConditionalGaussianMomentBudgets
import Foundations.Probability.InverseMomentAveraging
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Explicit Gaussian lower bounds on strike windows, with a
weighted good-event estimate. -/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The reference conditional Gaussian density is bounded below when
its variance lies between c*A and q*A. The variance interval also
covers factor-predictable correlations. -/
theorem smile_gaussianDensity_lower {x x₀ A sVar Aminus Aplus D Dplus R c q : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hMinus : 0 < Aminus) (hA₁ : Aminus ≤ A) (hA₂ : A ≤ Aplus)
    (hσ₁ : c*A ≤ sVar) (hσ₂ : sVar ≤ q*A) (hD : |D| ≤ Dplus) (hx : |x-x₀| ≤ R) :
    (Real.sqrt (2*Real.pi*(q*Aplus)))⁻¹ *
      Real.exp (-(R+Aplus/2+Dplus)^2/(2*c*Aminus)) ≤
      gaussianPDFReal (x₀-A/2+D) (Real.toNNReal sVar) x := by
  have hA := hMinus.trans_le hA₁
  have hUp := hA.trans_le hA₂
  have hσ : 0 < sVar := (mul_pos hc hA).trans_le hσ₁
  have hDen : 0 < 2*c*Aminus := by positivity
  have hShift : |x-(x₀-A/2+D)| ≤ R+Aplus/2+Dplus := by
    rw [show x-(x₀-A/2+D) = (x-x₀+A/2)-D from by ring]
    calc
      _ ≤ |x-x₀+A/2|+|D| := abs_sub _ _
      _ ≤ (|x-x₀|+|A/2|)+|D| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ A/2)]
        exact add_le_add (add_le_add hx (by linarith only [hA₂])) hD
  have hNA : (x-(x₀-A/2+D))^2 ≤ (R+Aplus/2+Dplus)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hShift 2
  have hExp : (x-(x₀-A/2+D))^2/(2*sVar) ≤ (R+Aplus/2+Dplus)^2/(2*c*Aminus) :=
    div_le_div₀ (sq_nonneg _) hNA hDen
      (by nlinarith only [(mul_le_mul_of_nonneg_left hA₁ hc.le).trans hσ₁])
  have hPref :
      (Real.sqrt (2*Real.pi*(q*Aplus)))⁻¹ ≤ (Real.sqrt (2*Real.pi*sVar))⁻¹ := by
    have hm := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hσ₂.trans (mul_le_mul_of_nonneg_left hA₂ hq.le))
      (show 0 ≤ 2*Real.pi by positivity))
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))).2 hm
  rw [gaussianPDFReal_def,Real.coe_toNNReal _ hσ.le]
  exact mul_le_mul hPref (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hExp))
    (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- If the bad event has mass at most ((m/(2M))^2), retaining
the good event preserves at least half of the factor's mean lower
bound. -/
theorem smile_good_event_weight_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : Ω → ℝ} (hV : Measurable V)
    (hVi : Integrable V μ) (hV₂ : Integrable (fun ω => (V ω)^2) μ)
    {G : Set Ω} (hG : MeasurableSet G) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hMean : m ≤ ∫ ω, V ω ∂μ) (hSecond : (∫ ω, (V ω)^2 ∂μ) ≤ M^2)
    (hBad : μ.real Gᶜ ≤ (m/(2*M))^2) :
    m/2 ≤ ∫ ω in G, V ω ∂μ := by
  let f := Gᶜ.indicator (fun _ : Ω => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hG.compl
  have hf₀ : ∀ᵐ ω ∂μ, 0 ≤ f ω := ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hfI : Integrable f μ := (integrable_const 1).indicator hG.compl
  have he (g : Ω → ℝ) : (fun ω => g ω*f ω) = Gᶜ.indicator g := by
    funext ω
    by_cases hω : ω ∈ Gᶜ
    · simp only [f,indicator_of_mem hω,mul_one]
    · simp only [f,indicator_of_notMem hω,mul_zero]
  have hInt : Integrable (fun ω => (V ω)^2*f ω) μ :=
    he (fun ω => (V ω)^2) ▸ (hV₂.indicator hG.compl)
  have h := sq_integral_mul_factor_le μ hV hf hf₀ hfI hInt
  simp only [he V,he (fun ω => (V ω)^2),f,integral_indicator hG.compl] at h
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  have hSub : (∫ ω in Gᶜ, (V ω)^2 ∂μ) ≤ M^2 :=
    (setIntegral_le_integral hV₂ (ae_of_all _ fun ω => sq_nonneg (V ω))).trans hSecond
  have hProd : μ.real Gᶜ*(∫ ω in Gᶜ, (V ω)^2 ∂μ) ≤ (m/2)^2 := calc
    _ ≤ (m/(2*M))^2*M^2 := mul_le_mul hBad hSub (integral_nonneg_of_ae (ae_of_all _ fun ω => sq_nonneg (V ω)))
      (sq_nonneg _)
    _ = _ := by field_simp [hM.ne']
  have hBadI : (∫ ω in Gᶜ, V ω ∂μ) ≤ m/2 :=
    nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using h.trans hProd)
  rw [setIntegral_compl hG hVi] at hBadI
  linarith only [hBadI,hMean]

private theorem measureReal_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf₀ : 0 ≤ᵐ[μ] f) (hfI : Integrable f μ)
    {q B ε : ℝ} (hq : 0 < q) (hE : (∫ ω, f ω ∂μ) ≤ B) (hB : B ≤ q*ε) :
    μ.real {ω | q < f ω} ≤ ε := by
  have h := (mul_meas_ge_le_integral_of_nonneg hf₀ hfI q).trans (hE.trans hB)
  have hSub : {ω | q < f ω} ⊆ {ω | q ≤ f ω} := by
    intro ω hω
    exact (show q < f ω from hω).le
  refine (measureReal_mono (μ := μ) hSub).trans ?_
  exact le_of_mul_le_mul_left h hq

/-- The three moment thresholds in the constructive smile bound
leave a bad event of probability at most the prescribed budget. The
quadratic moment budget allows the zero-displacement case directly. -/
theorem smile_good_event_of_moment_budgets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A D : Ω → ℝ}
    (hA : Measurable A) (hD : Measurable D) (hA₀ : ∀ᵐ ω ∂μ, 0 < A ω)
    (hAi : Integrable A μ) (hAinv : Integrable (fun ω => (A ω)⁻¹) μ)
    (hDi : Integrable (fun ω => (D ω)^2) μ)
    {ε N B C : ℝ} (hε : 0 < ε) (hN : 0 < N) (hB : 0 < B) (hC : 0 ≤ C)
    (hNmean : (∫ ω, (A ω)⁻¹ ∂μ) ≤ N) (hBmean : (∫ ω, A ω ∂μ) ≤ B)
    (hCmean : (∫ ω, (D ω)^2 ∂μ) ≤ C) :
    let Aminus := ε/(3*N)
    let Aplus := 3*B/ε
    let Dplus := Real.sqrt (3*C/ε)
    let G := {ω | Aminus ≤ A ω ∧ A ω ≤ Aplus ∧ |D ω| ≤ Dplus}
    MeasurableSet G ∧ μ.real Gᶜ ≤ ε := by
  dsimp only
  let a := ε/(3*N)
  let b := 3*B/ε
  let d := Real.sqrt (3*C/ε)
  let L := {ω | A ω < a}
  let U := {ω | b < A ω}
  let H := {ω | d < |D ω|}
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hLower : μ.real L ≤ ε/3 := by
    have hSub : L ≤ᵐ[μ] {ω | a⁻¹ < (A ω)⁻¹} := by
      filter_upwards [hA₀] with ω hω hL
      exact (inv_lt_inv₀ ha hω).2 hL
    have hBudget : N ≤ a⁻¹*(ε/3) := by
      dsimp only [a]
      field_simp [hN.ne',hε.ne'] ; norm_num
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hSub)).trans
      (measureReal_tail_le μ (hA₀.mono fun _ h => (inv_pos.mpr h).le) hAinv
        (inv_pos.mpr ha) hNmean hBudget)
  have hUpper : μ.real U ≤ ε/3 := by
    apply measureReal_tail_le μ (hA₀.mono fun _ h => h.le) hAi hb hBmean
    dsimp only [b]
    field_simp [hε.ne'] ; norm_num
  have hCorr : μ.real H ≤ ε/3 := by
    by_cases hC₀ : C = 0
    · have hZero : (∫ ω, (D ω)^2 ∂μ) = 0 :=
        le_antisymm (hCmean.trans hC₀.le) (integral_nonneg (fun _ => sq_nonneg _))
      have hSq : (fun ω => (D ω)^2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hDi).1 hZero
      have hnull : μ H = 0 := by
        have hOff : ∀ᵐ ω ∂μ, ¬ d < |D ω| := by
          filter_upwards [hSq] with ω hω
          have e : D ω = 0 := sq_eq_zero_iff.mp hω
          rw [e,abs_zero]
          exact not_lt_of_ge hd
        simpa only [H,not_not] using ae_iff.mp hOff
      simp only [measureReal_def,hnull,ENNReal.toReal_zero]
      positivity
    · have hd₂ : d^2 = 3*C/ε := Real.sq_sqrt (by positivity)
      have hd₂Pos : 0 < d^2 := hd₂ ▸ (by positivity : 0 < 3*C/ε)
      have hSub : H ⊆ {ω | d^2 < (D ω)^2} := by
        intro ω hω
        have h := pow_lt_pow_left₀ (show d < |D ω| from hω) hd (by decide : (2 : ℕ) ≠ 0)
        rwa [sq_abs] at h
      refine (measureReal_mono hSub).trans
        (measureReal_tail_le μ (ae_of_all _ fun _ => sq_nonneg _) hDi hd₂Pos hCmean ?_)
      rw [hd₂]
      field_simp [hε.ne'] ; norm_num
  constructor
  · exact (measurableSet_le measurable_const hA).inter
      ((measurableSet_le hA measurable_const).inter (measurableSet_le (continuous_abs.measurable.comp hD) measurable_const))
  · change μ.real ({ω | a ≤ A ω ∧ A ω ≤ b ∧ |D ω| ≤ d}ᶜ) ≤ ε
    have hDecomp : {ω | a ≤ A ω ∧ A ω ≤ b ∧ |D ω| ≤ d}ᶜ = (L ∪ U) ∪ H := by
      ext ω
      simp only [mem_compl_iff,mem_ofPred_eq,mem_union,L,U,H,not_and_or,not_le]
      tauto
    rw [hDecomp]
    linarith only [measureReal_union_le (μ := μ) (L ∪ U) H,
      measureReal_union_le (μ := μ) L U,hLower,hUpper,hCorr]

/-- The weighted log-price density on a fixed strike window has the
explicit positive minorant of the good-event construction in
Theorem 24.1. -/
theorem smile_weighted_density_lower_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V A D sVar : Ω → ℝ} (hV : Measurable V) (hV₀ : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hVi : Integrable V μ) (hV₂ : Integrable (fun ω => (V ω)^2) μ)
    {G : Set Ω} (hG : MeasurableSet G)
    {m M x x₀ R c q Aminus Aplus Dplus : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hMean : m ≤ ∫ ω, V ω ∂μ) (hSecond : (∫ ω, (V ω)^2 ∂μ) ≤ M^2)
    (hBad : μ.real Gᶜ ≤ (m/(2*M))^2)
    (hc : 0 < c) (hq : 0 < q) (hMinus : 0 < Aminus) (hx : |x-x₀| ≤ R)
    (hGood : ∀ᵐ ω ∂μ.restrict G, Aminus ≤ A ω ∧ A ω ≤ Aplus ∧ |D ω| ≤ Dplus)
    (hVar : ∀ᵐ ω ∂μ, c*A ω ≤ sVar ω ∧ sVar ω ≤ q*A ω)
    (hI : Integrable (fun ω => V ω*
      gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x) μ) :
    (m/2)*((Real.sqrt (2*Real.pi*(q*Aplus)))⁻¹ *
      Real.exp (-(R+Aplus/2+Dplus)^2/(2*c*Aminus))) ≤
      ∫ ω, V ω*gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x ∂μ := by
  let d := (Real.sqrt (2*Real.pi*(q*Aplus)))⁻¹ *
    Real.exp (-(R+Aplus/2+Dplus)^2/(2*c*Aminus))
  have hd : 0 ≤ d := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hWeight := smile_good_event_weight_lower μ hV hVi hV₂ hG hm hM hMean hSecond hBad
  have hG₁ : ∀ᵐ ω ∂μ.restrict G, V ω*d ≤
      V ω*gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x := by
    filter_upwards [hGood,hVar.filter_mono ae_restrict_le,hV₀.filter_mono ae_restrict_le] with ω h hσ hV'
    exact mul_le_mul_of_nonneg_left (smile_gaussianDensity_lower hc hq hMinus h.1 h.2.1 hσ.1 hσ.2 h.2.2 hx) hV'
  have hG₂ := integral_mono_ae ((hVi.mul_const d).integrableOn (s := G)) hI.integrableOn hG₁
  rw [integral_mul_const] at hG₂
  refine (mul_le_mul_of_nonneg_right hWeight hd).trans (hG₂.trans ?_)
  apply setIntegral_le_integral hI
  filter_upwards [hV₀] with ω hw
  exact mul_nonneg hw (gaussianPDFReal_nonneg _ _ _)

/-- The weighted Gaussian density is integrable at each log strike.
A second moment of the terminal factor and a first inverse moment of
the integrated variance suffice. -/
theorem integrable_smile_weighted_gaussianDensity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V A D sVar : Ω → ℝ} (hV : Measurable V) (hA : Measurable A)
    (hD : Measurable D) (hσ : Measurable sVar)
    (hV₂ : Integrable (fun ω => (V ω)^2) μ)
    (hA₀ : ∀ᵐ ω ∂μ, 0 < A ω) (hAinv : Integrable (fun ω => (A ω)⁻¹) μ)
    {c x x₀ : ℝ} (hc : 0 < c) (hVar : ∀ᵐ ω ∂μ, c*A ω ≤ sVar ω) :
    Integrable (fun ω => V ω*gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x) μ := by
  let p := fun ω => gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x
  have hp : Measurable p := measurable_uncurry_gaussianPDFReal.comp
    (((measurable_const.sub (hA.div_const 2)).add hD).prodMk
      (hσ.real_toNNReal.prodMk measurable_const))
  have hP₂ : Integrable (fun ω => (p ω)^2) μ := by
    let C := (2*Real.pi*c)⁻¹
    apply (hAinv.const_mul C).mono' ((hp.pow_const 2).aestronglyMeasurable)
    filter_upwards [hVar,hA₀] with ω hσ' ha
    have hsv := (mul_pos hc ha).trans_le hσ'
    have hP₀ : 0 ≤ p ω := gaussianPDFReal_nonneg _ _ _
    have he : p ω ≤ (Real.sqrt (2*Real.pi*sVar ω))⁻¹ := by
      dsimp only [p]
      rw [gaussianPDFReal_def,Real.coe_toNNReal _ hsv.le]
      nth_rw 2 [← mul_one ((Real.sqrt (2*Real.pi*sVar ω))⁻¹)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ hP₀ he 2).trans ?_
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    dsimp only [C]
    rw [← mul_inv]
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ' (by positivity)
  exact ((memLp_two_iff_integrable_sq hV.aestronglyMeasurable).2 hV₂).integrable_mul
    ((memLp_two_iff_integrable_sq hp.aestronglyMeasurable).2 hP₂)

/-- The integrated variance and its inverse inherit first moment
bounds from the factor on the time slices. -/
theorem smile_integrated_variance_moment_budgets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (V : ℝ → Ω → ℝ) (hV : Measurable (Function.uncurry V))
    (hVi : Integrable (Function.uncurry V) ((volume.restrict (Ioc 0 t)).prod μ))
    (hPos : ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod μ, 0 < V z.1 z.2)
    {N M : ℝ}
    (hMean : ∀ᵐ u ∂volume.restrict (Ioc 0 t), (∫ ω, V u ω ∂μ) ≤ M)
    (hInv : ∀ᵐ u ∂volume.restrict (Ioc 0 t),
      Integrable (fun ω => (V u ω)⁻¹) μ ∧ (∫ ω, (V u ω)⁻¹ ∂μ) ≤ N) :
    let A := fun ω => b*(∫ u in 0..t, V u ω)
    Measurable A ∧ (∀ᵐ ω ∂μ, 0 < A ω) ∧
      (Integrable A μ ∧ (∫ ω, A ω ∂μ) ≤ b*M*t) ∧
      (Integrable (fun ω => (A ω)⁻¹) μ ∧ (∫ ω, (A ω)⁻¹ ∂μ) ≤ N/(b*t)) := by
  dsimp only
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  have hν : ν.real univ = t := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ht.le]
  simp only [intervalIntegral.integral_of_le ht.le]
  have hA : Measurable (fun ω => ∫ u, V u ω ∂ν) :=
    (hV.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hPathPos : ∀ᵐ ω ∂μ, ∀ᵐ u ∂ν, 0 < V u ω :=
    (Measure.ae_ae_comm (p := fun (u : ℝ) (ω : Ω) => 0 < V u ω)
      (measurableSet_lt measurable_const hV)).1 (Measure.ae_ae_of_ae_prod hPos)
  have hPathI := ((integrable_prod_iff' hV.aestronglyMeasurable).1 hVi).1
  have hA₀ : ∀ᵐ ω ∂μ, 0 < b*(∫ u, V u ω ∂ν) := by
    filter_upwards [hPathPos,hPathI] with ω hw hi
    apply mul_pos hb
    apply (integral_pos_iff_support_of_nonneg_ae (hw.mono fun _ h => h.le) hi).2
    have hUniv : Function.support (fun u => V u ω) =ᵐ[ν] (univ : Set ℝ) :=
      hw.mono fun _ hu => by simp [hu.ne']
    have hh := measure_congr hUniv
    rw [hh]
    have hνPos : 0 < (ν univ).toReal := by simpa only [← measureReal_def,hν] using ht
    exact (ENNReal.toReal_pos_iff.mp hνPos).1
  have hIntegrable := (Integrable.integral_prod_right hVi).const_mul b
  refine ⟨hA.const_mul b,hA₀,⟨hIntegrable,?_⟩,?_⟩
  · rw [integral_const_mul,← integral_integral_swap hVi]
    have h := integral_mono_ae (Integrable.integral_prod_left hVi) (integrable_const M) hMean
    have hBound : (∫ u, ∫ ω, V u ω ∂μ ∂ν) ≤ t*M := by
      simp only [integral_const,smul_eq_mul] at h
      change (∫ u, ∫ ω, V u ω ∂μ ∂ν) ≤ ν.real univ*M at h
      rwa [hν] at h
    exact (mul_le_mul_of_nonneg_left hBound hb.le).trans_eq (by ring)
  · have h := DufetelleMath.Probability.integral_inverse_rpow_interval_average_le
      μ ht V hV hVi hPos (by norm_num : (0:ℝ) < 1) (by simpa only [Real.rpow_neg_one] using hInv)
    simp only [Real.rpow_neg_one,sub_zero,intervalIntegral.integral_of_le ht.le] at h
    have he (ω : Ω) : (b*(∫ u, V u ω ∂ν))⁻¹ =
        (b*t)⁻¹*((∫ u, V u ω ∂ν)/t)⁻¹ := by
      rw [div_eq_mul_inv,mul_inv,mul_inv,mul_inv,inv_inv]
      calc
        _ = b⁻¹*(∫ u, V u ω ∂ν)⁻¹ := rfl
        _ = _ := by field_simp [ht.ne']
    change Integrable (fun ω => (b*(∫ u, V u ω ∂ν))⁻¹) μ ∧
      (∫ ω, (b*(∫ u, V u ω ∂ν))⁻¹ ∂μ) ≤ N/(b*t)
    simp_rw [he]
    refine ⟨h.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr (mul_nonneg hb.le ht.le))).trans_eq (by ring)

/-- The constructive density lower bound holds with thresholds fixed
by the integrated variance, its inverse and the correlated
displacement. With N = sup(E[1/V])/(b*t₀), B = b*T*sup(E[V]) and
C = ρmax²*B these are the thresholds of Theorem 24.1. -/
theorem smile_weighted_density_lower_of_moment_budgets
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V A D sVar : Ω → ℝ}
    (hV : Measurable V) (hV₀ : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hVi : Integrable V μ) (hV₂ : Integrable (fun ω => (V ω)^2) μ)
    (hA : Measurable A) (hD : Measurable D) (hσ : Measurable sVar)
    (hA₀ : ∀ᵐ ω ∂μ, 0 < A ω)
    (hAi : Integrable A μ) (hAinv : Integrable (fun ω => (A ω)⁻¹) μ)
    (hDi : Integrable (fun ω => (D ω)^2) μ)
    {m M x x₀ R c q N B C : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hN : 0 < N) (hB : 0 < B) (hC : 0 ≤ C)
    (hMean : m ≤ ∫ ω, V ω ∂μ) (hSecond : (∫ ω, (V ω)^2 ∂μ) ≤ M^2)
    (hNmean : (∫ ω, (A ω)⁻¹ ∂μ) ≤ N) (hBmean : (∫ ω, A ω ∂μ) ≤ B)
    (hCmean : (∫ ω, (D ω)^2 ∂μ) ≤ C)
    (hc : 0 < c) (hq : 0 < q) (hx : |x-x₀| ≤ R)
    (hVar : ∀ᵐ ω ∂μ, c*A ω ≤ sVar ω ∧ sVar ω ≤ q*A ω) :
    let ε := (m/(2*M))^2
    let Aminus := ε/(3*N)
    let Aplus := 3*B/ε
    let Dplus := Real.sqrt (3*C/ε)
    let d := (m/2)*((Real.sqrt (2*Real.pi*(q*Aplus)))⁻¹ *
      Real.exp (-(R+Aplus/2+Dplus)^2/(2*c*Aminus)))
    0 < d ∧ d ≤ ∫ ω, V ω*gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x ∂μ := by
  dsimp only
  let ε := (m/(2*M))^2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let Aminus := ε/(3*N)
  let Aplus := 3*B/ε
  let Dplus := Real.sqrt (3*C/ε)
  have hl : 0 < Aminus := by dsimp only [Aminus]; positivity
  have hu : 0 < Aplus := by dsimp only [Aplus]; positivity
  let G := {ω | Aminus ≤ A ω ∧ A ω ≤ Aplus ∧ |D ω| ≤ Dplus}
  have hG : MeasurableSet G ∧ μ.real Gᶜ ≤ ε :=
    smile_good_event_of_moment_budgets μ hA hD hA₀ hAi hAinv hDi hε hN hB hC
      hNmean hBmean hCmean
  refine ⟨by change 0 < (m/2)*((Real.sqrt (2*Real.pi*(q*Aplus)))⁻¹ * _); positivity, ?_⟩
  exact smile_weighted_density_lower_of_good_event μ hV hV₀ hVi hV₂ hG.1 hm hM
    hMean hSecond hG.2 hc hq hl hx (ae_restrict_mem hG.1) hVar
    (integrable_smile_weighted_gaussianDensity μ hV hA hD hσ hV₂ hA₀ hAinv hc
      (hVar.mono fun _ hv => hv.1))

end DufetelleMath.MathematicalFinance
