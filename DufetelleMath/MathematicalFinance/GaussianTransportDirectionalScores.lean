/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianTransportScoreMoments
import Foundations.Probability.UniformFiniteMomentEnvelope
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Directional integrability bounds for nonlinear Gaussian scores. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- The first relative Gaussian score preserves the L² size of a common
directional envelope. The random coefficients only need their own moments;
they need not be independent of that envelope. -/
theorem gaussian_first_score_L1_of_directional_gain
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g i j₁ P P₁ b b₁ d : Ω → ℝ)
    (hg : HasLaw g (gaussianReal 0 1) μ) (hi : HasAllFiniteMoments μ i)
    (hj₁ : HasAllFiniteMoments μ j₁) (hb : HasAllFiniteMoments μ b) (hb₁ : HasAllFiniteMoments μ b₁)
    (hd : MemLp d 2 μ) (hP : AEStronglyMeasurable P μ) (hP₁ : AEStronglyMeasurable P₁ μ)
    (hB : ∀ᵐ z ∂μ, |P z| ≤ |b z| * |d z| ∧ |P₁ z| ≤ |b₁ z| * |d z|) :
    let C := fun z => |g z| * |i z| * |b z|+|i z| * |b₁ z|+|b z| * |j₁ z| * |i z|^2
    let S := fun z => gaussianIntegrationByPartsWeight (g z) (i z*P z) (i z*P₁ z-P z*j₁ z*(i z)^2)
    HasAllFiniteMoments μ C ∧ Integrable S μ ∧
      (∫ z,|S z| ∂μ) ≤ Real.sqrt (∫ z,(C z)^2 ∂μ)*Real.sqrt (∫ z,(d z)^2 ∂μ) := by
  intro C S
  have hgM : HasAllFiniteMoments μ g := by
    intro p hp
    exact ((hg.map_eq.symm ▸ memLp_id_gaussianReal' p hp)).comp_of_map hg.aemeasurable
  have hAbs {f : Ω → ℝ} (hf : HasAllFiniteMoments μ f) :
      HasAllFiniteMoments μ (fun z => |f z|) :=
    fun p hp => (hf p hp).abs
  have hCa : HasAllFiniteMoments μ C :=
    ((((hAbs hgM).mul (hAbs hi)).mul (hAbs hb)).add ((hAbs hi).mul (hAbs hb₁))).add
      (((hAbs hb).mul (hAbs hj₁)).mul ((hAbs hi).pow 2))
  have hC₂ : MemLp C 2 μ := hCa 2 (by norm_num)
  have hC₀ (z : Ω) : 0 ≤ C z := by dsimp only [C]; positivity
  have hInt : Integrable (fun z => C z* |d z|) μ := hC₂.integrable_mul hd.abs
  have hSb : ∀ᵐ z ∂μ, |S z| ≤ C z* |d z| := by
    filter_upwards [hB] with z hz
    dsimp only [S,gaussianIntegrationByPartsWeight]
    refine (abs_sub (g z*(i z*P z)) (i z*P₁ z-P z*j₁ z*(i z)^2)).trans ?_
    refine (add_le_add (le_refl _) (abs_sub (i z*P₁ z) (P z*j₁ z*(i z)^2))).trans ?_
    simp only [abs_mul,abs_pow]
    have h₁ := mul_le_mul_of_nonneg_left hz.1 (mul_nonneg (abs_nonneg (g z)) (abs_nonneg (i z)))
    have h₂ := mul_le_mul_of_nonneg_left hz.2 (abs_nonneg (i z))
    have h₃ := mul_le_mul_of_nonneg_right hz.1 (show 0 ≤ |j₁ z| * |i z|^2 by positivity)
    have H := add_le_add (add_le_add h₁ h₂) h₃
    calc
      _ = |g z| * |i z| * |P z|+|i z| * |P₁ z|+|P z| * (|j₁ z| * |i z|^2) := by ring
      _ ≤ _ := H.trans_eq (by dsimp only [C]; ring)
  have hSm : AEStronglyMeasurable S μ := by
    have hiₘ := (hi 2 (by norm_num)).aestronglyMeasurable
    have hJₘ := (hj₁ 2 (by norm_num)).aestronglyMeasurable
    exact (hg.aemeasurable.aestronglyMeasurable.mul (hiₘ.mul hP)).sub
      ((hiₘ.mul hP₁).sub ((hP.mul hJₘ).mul (hiₘ.pow 2)))
  have hS := hInt.mono' hSm (by simpa only [Real.norm_eq_abs] using hSb)
  refine ⟨hCa,hS,(integral_mono_ae hS.abs hInt hSb).trans ?_⟩
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ hC₀) (ae_of_all _ fun z => abs_nonneg (d z))
    (by simpa using hC₂) (by rw [ENNReal.ofReal_ofNat]; exact hd.abs)
  simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using hCS

/-- The score polynomials preserve common random coefficients over a
family of directions and base points. The Jacobian and its derivative
budgets may vary with the base point within the common envelope. -/
theorem gaussian_mixed_score_uniform_directional_envelope
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (d e i j₁ j₂ P P₁ P₂ Q Q₁ Q₂ Zkl Zgkl : E → Ω → ℝ)
    (hg : HasLaw g (gaussianReal 0 1) μ)
    (hi : UniformFiniteMomentEnvelope μ 1 i)
    (hj₁ : UniformFiniteMomentEnvelope μ 1 j₁) (hj₂ : UniformFiniteMomentEnvelope μ 1 j₂)
    (hP : UniformFiniteMomentEnvelope μ d P) (hP₁ : UniformFiniteMomentEnvelope μ d P₁)
    (hP₂ : UniformFiniteMomentEnvelope μ d P₂)
    (hQ : UniformFiniteMomentEnvelope μ e Q) (hQ₁ : UniformFiniteMomentEnvelope μ e Q₁)
    (hQ₂ : UniformFiniteMomentEnvelope μ e Q₂)
    (hZkl : UniformFiniteMomentEnvelope μ (d*e) Zkl) (hZgkl : UniformFiniteMomentEnvelope μ (d*e) Zgkl) :
    let I := fun (v v' : E → Ω → ℝ) k ω => gaussianIntegrationByPartsWeight (g ω) (v k ω) (v' k ω)
    let A₀ := P*Q
    let A₁ := P₁*Q+P*Q₁
    let A₂ := P₂*Q+2*P₁*Q₁+P*Q₂
    let Y := A₀*i
    let Y₁ := A₁*i-A₀*j₁*i^2
    let Y₂ := A₂*i-2*A₁*j₁*i^2-A₀*j₂*i^2+2*A₀*j₁^2*i^3
    let flux := Zkl+I Y Y₁
    let flux₁ := Zgkl+Y+I Y₁ Y₂
    UniformFiniteMomentEnvelope μ d (I (P*i) (P₁*i-P*j₁*i^2)) ∧
      UniformFiniteMomentEnvelope μ e (I (Q*i) (Q₁*i-Q*j₁*i^2)) ∧
      UniformFiniteMomentEnvelope μ (d*e) (I (flux*i) (flux₁*i-flux*j₁*i^2)) := by
  intro I A₀ A₁ A₂ Y Y₁ Y₂ flux flux₁
  have hgMom : HasAllFiniteMoments μ g := by
    intro p hp
    exact ((hg.map_eq.symm ▸ memLp_id_gaussianReal' p hp)).comp_of_map hg.aemeasurable
  have hTwo : HasAllFiniteMoments μ (2 : Ω → ℝ) := HasAllFiniteMoments.const 2
  have hI {h f f' : E → Ω → ℝ} (hf : UniformFiniteMomentEnvelope μ h f) (hf' : UniformFiniteMomentEnvelope μ h f') :
      UniformFiniteMomentEnvelope μ h (I f f') := (hf.mul_common_left hgMom).sub hf'
  have hA₀ : UniformFiniteMomentEnvelope μ (d*e) A₀ := hP.mul hQ
  have hA₁ : UniformFiniteMomentEnvelope μ (d*e) A₁ := (hP₁.mul hQ).add (hP.mul hQ₁)
  have hA₂ : UniformFiniteMomentEnvelope μ (d*e) A₂ :=
    ((hP₂.mul hQ).add ((hP₁.mul_common_left hTwo).mul hQ₁)).add (hP.mul hQ₂)
  have hY : UniformFiniteMomentEnvelope μ (d*e) Y := hA₀.mul_right hi
  have hY₁ : UniformFiniteMomentEnvelope μ (d*e) Y₁ :=
    (hA₁.mul_right hi).sub ((hA₀.mul_right hj₁).mul_right (hi.pow_coeff 2))
  have hY₂ : UniformFiniteMomentEnvelope μ (d*e) Y₂ :=
    (((hA₂.mul_right hi).sub (((hA₁.mul_common_left hTwo).mul_right hj₁).mul_right (hi.pow_coeff 2))).sub
      ((hA₀.mul_right hj₂).mul_right (hi.pow_coeff 2))).add
      (((hA₀.mul_common_left hTwo).mul_right (hj₁.pow_coeff 2)).mul_right (hi.pow_coeff 3))
  have hF : UniformFiniteMomentEnvelope μ (d*e) flux := hZkl.add (hI hY hY₁)
  have hF₁ : UniformFiniteMomentEnvelope μ (d*e) flux₁ := (hZgkl.add hY).add (hI hY₁ hY₂)
  exact ⟨hI (hP.mul_right hi) ((hP₁.mul_right hi).sub ((hP.mul_right hj₁).mul_right (hi.pow_coeff 2))),
    hI (hQ.mul_right hi) ((hQ₁.mul_right hi).sub ((hQ.mul_right hj₁).mul_right (hi.pow_coeff 2))),
    hI (hF.mul_right hi) ((hF₁.mul_right hi).sub ((hF.mul_right hj₁).mul_right (hi.pow_coeff 2)))⟩

/-- Mixed nonlinear scores inherit the product envelope of the two
directions. Only the coefficients of this envelope use all-order moments. -/
theorem gaussian_mixed_score_directional_envelope
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d e g i j₁ j₂ P P₁ P₂ Q Q₁ Q₂ Zkl Zgkl : Ω → ℝ)
    (hg : HasLaw g (gaussianReal 0 1) μ) (hi : HasAllFiniteMoments μ i)
    (hj₁ : HasAllFiniteMoments μ j₁) (hj₂ : HasAllFiniteMoments μ j₂)
    (hP : FiniteMomentEnvelope μ d P) (hP₁ : FiniteMomentEnvelope μ d P₁) (hP₂ : FiniteMomentEnvelope μ d P₂)
    (hQ : FiniteMomentEnvelope μ e Q) (hQ₁ : FiniteMomentEnvelope μ e Q₁) (hQ₂ : FiniteMomentEnvelope μ e Q₂)
    (hZkl : FiniteMomentEnvelope μ (d*e) Zkl) (hZgkl : FiniteMomentEnvelope μ (d*e) Zgkl) :
    let I := fun (v v' : Ω → ℝ) z => gaussianIntegrationByPartsWeight (g z) (v z) (v' z)
    let A₀ := P*Q
    let A₁ := P₁*Q+P*Q₁
    let A₂ := P₂*Q+2*P₁*Q₁+P*Q₂
    let Y := A₀*i
    let Y₁ := A₁*i-A₀*j₁*i^2
    let Y₂ := A₂*i-2*A₁*j₁*i^2-A₀*j₂*i^2+2*A₀*j₁^2*i^3
    let flux := Zkl+I Y Y₁
    let flux₁ := Zgkl+Y+I Y₁ Y₂
    FiniteMomentEnvelope μ d (I (P*i) (P₁*i-P*j₁*i^2)) ∧
      FiniteMomentEnvelope μ e (I (Q*i) (Q₁*i-Q*j₁*i^2)) ∧
      FiniteMomentEnvelope μ (d*e) (I (flux*i) (flux₁*i-flux*j₁*i^2)) := by
  intro I A₀ A₁ A₂ Y Y₁ Y₂ flux flux₁
  let c := fun (f : Ω → ℝ) (_ : Unit) => f
  have hUnit {d f : Ω → ℝ} (h : FiniteMomentEnvelope μ d f) :
      UniformFiniteMomentEnvelope μ (c d) (c f) := by
    obtain ⟨hm,b,hb,h⟩ := h
    exact ⟨b,hb,fun _ => ⟨hm,h⟩⟩
  have hOne {f : Ω → ℝ} (h : HasAllFiniteMoments μ f) : UniformFiniteMomentEnvelope μ 1 (c f) :=
    hUnit (FiniteMomentEnvelope.of_moments h)
  have hAt {d f : Unit → Ω → ℝ} (h : UniformFiniteMomentEnvelope μ d f) :
      FiniteMomentEnvelope μ (d ()) (f ()) := by
    obtain ⟨b,hb,he⟩ := h
    exact ⟨(he ()).1,b,hb,(he ()).2⟩
  obtain ⟨h₁,h₂,h₃⟩ := gaussian_mixed_score_uniform_directional_envelope μ g (c d) (c e) (c i) (c j₁)
    (c j₂) (c P) (c P₁) (c P₂) (c Q) (c Q₁) (c Q₂) (c Zkl) (c Zgkl) hg
    (hOne hi) (hOne hj₁) (hOne hj₂) (hUnit hP) (hUnit hP₁) (hUnit hP₂) (hUnit hQ)
    (hUnit hQ₁) (hUnit hQ₂) (hUnit hZkl) (hUnit hZgkl)
  exact ⟨hAt h₁,hAt h₂,hAt h₃⟩

/-- An L⁴ budget for each direction is enough to integrate the mixed
score under the product envelope. -/
theorem abs_integral_mixed_score_le_of_fourth_envelopes
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d e S : Ω → ℝ}
    (hS : FiniteMomentEnvelope μ (d*e) S) (hd : MemLp d 4 μ) (he : MemLp e 4 μ) :
    ∃ c : Ω → ℝ, HasAllFiniteMoments μ c ∧ Integrable S μ ∧
      (∫ z,|S z| ∂μ) ≤ lpNorm c 2 μ*(lpNorm d 4 μ*lpNorm e 4 μ) := by
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hde : MemLp (d*e) 2 μ := hd.mul he
  obtain ⟨c,hc,hI,hB⟩ := hS.integral_abs_le hde
  have hTwo {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
      lpNorm f 2 μ = Real.sqrt (∫ z,(f z)^2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    rw [Real.sqrt_eq_rpow,one_div]
  rw [← hTwo (hc 2 (by norm_num)).aestronglyMeasurable, ← hTwo hde.aestronglyMeasurable] at hB
  have hLP : lpNorm (d*e) 2 μ ≤ lpNorm d 4 μ*lpNorm e 4 μ := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hd.eLpNorm_ne_top he.eLpNorm_ne_top) ?_
    simpa only [smul_eq_mul] using
      (eLpNorm_smul_le_mul_eLpNorm (r := 2) hd.aestronglyMeasurable he.aestronglyMeasurable)
  exact ⟨c,hc,hI,hB.trans (mul_le_mul_of_nonneg_left hLP lpNorm_nonneg)⟩

/-- Common cell envelopes also control a grid, including all cross
terms in its second derivative. -/
theorem gaussian_grid_uniform_relative_score_envelopes
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (d : E → Ω → ℝ) (S Q : ι → E → Ω → ℝ)
    (hS : ∀ i, UniformFiniteMomentEnvelope μ d (S i))
    (hQ : ∀ i, UniformFiniteMomentEnvelope μ (d*d) (Q i)) :
    let Ssum := ∑ i,S i
    UniformFiniteMomentEnvelope μ d Ssum ∧
      UniformFiniteMomentEnvelope μ (d*d) (Ssum*Ssum+∑ i,(Q i-S i*S i)) := by
  intro Ssum
  have hSD : UniformFiniteMomentEnvelope μ d Ssum :=
    UniformFiniteMomentEnvelope.finset_sum Finset.univ d S (fun i _ => hS i)
  have hCorr := UniformFiniteMomentEnvelope.finset_sum Finset.univ (d*d) (fun i => Q i-S i*S i)
    (fun i _ => (hQ i).sub ((hS i).mul (hS i)))
  exact ⟨hSD,(hSD.mul hSD).add hCorr⟩

/-- A grid inherits the directional envelope of the first scores and
the quadratic envelope of the second scores, including their cross terms. -/
theorem gaussian_grid_relative_score_envelopes
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (d : Ω → ℝ) (S Q : ι → Ω → ℝ)
    (hS : ∀ i, FiniteMomentEnvelope μ d (S i))
    (hQ : ∀ i, FiniteMomentEnvelope μ (d*d) (Q i)) :
    let Ssum := ∑ i,S i
    FiniteMomentEnvelope μ d Ssum ∧
      FiniteMomentEnvelope μ (d*d) (Ssum*Ssum+∑ i,(Q i-S i*S i)) := by
  intro Ssum
  have hSD : FiniteMomentEnvelope μ d Ssum :=
    FiniteMomentEnvelope.finset_sum Finset.univ d S (fun i _ => hS i)
  have hCorr := FiniteMomentEnvelope.finset_sum Finset.univ (d*d) (fun i => Q i-S i*S i)
    (fun i _ => (hQ i).sub ((hS i).mul (hS i)))
  exact ⟨hSD,(hSD.mul hSD).add hCorr⟩

/-- A fixed physical law and common coefficient budgets give a uniform
first-score gain over all directions with a supplied L² envelope size. -/
theorem gaussian_first_score_uniform_L1_gain
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g i j₁ b b₁ : Ω → ℝ) (P P₁ d : E → Ω → ℝ)
    (hg : HasLaw g (gaussianReal 0 1) μ) (hi : HasAllFiniteMoments μ i)
    (hj₁ : HasAllFiniteMoments μ j₁) (hb : HasAllFiniteMoments μ b) (hb₁ : HasAllFiniteMoments μ b₁)
    (hd : ∀ k, MemLp (d k) 2 μ) (hP : ∀ k, AEStronglyMeasurable (P k) μ)
    (hP₁ : ∀ k, AEStronglyMeasurable (P₁ k) μ)
    (hB : ∀ k, ∀ᵐ z ∂μ, |P k z| ≤ |b z| * |d k z| ∧ |P₁ k z| ≤ |b₁ z| * |d k z|)
    (size : E → ℝ) {M : ℝ} (hM : 0 ≤ M) (hSize : ∀ k, lpNorm (d k) 2 μ ≤ M*size k) :
    let S := fun k z => gaussianIntegrationByPartsWeight (g z) (i z*P k z)
      (i z*P₁ k z-P k z*j₁ z*(i z)^2)
    ∃ B ≥ 0, ∀ k, Integrable (S k) μ ∧ (∫ z,|S k z| ∂μ) ≤ B*size k := by
  intro S
  let C := fun z => |g z| * |i z| * |b z|+|i z| * |b₁ z|+|b z| * |j₁ z| * |i z|^2
  refine ⟨Real.sqrt (∫ z,(C z)^2 ∂μ)*M,mul_nonneg (Real.sqrt_nonneg _) hM,fun k => ?_⟩
  obtain ⟨_,hI,hBnd⟩ := gaussian_first_score_L1_of_directional_gain μ g i j₁ (P k) (P₁ k)
    b b₁ (d k) hg hi hj₁ hb hb₁ (hd k) (hP k) (hP₁ k) (hB k)
  have hE : lpNorm (d k) 2 μ = Real.sqrt (∫ z,(d k z)^2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hd k).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    rw [Real.sqrt_eq_rpow,one_div]
  refine ⟨hI,hBnd.trans ?_⟩
  rw [← hE]
  exact (mul_le_mul_of_nonneg_left (hSize k) (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Uniform cell envelopes combine into a first-score L¹ budget of
calendar degree one and a second-score L¹ budget of degree two. -/
theorem gaussian_grid_score_uniform_L1_bounds
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (d₂ d₄ : E → Ω → ℝ) (S Q : ι → E → Ω → ℝ)
    (hS₂ : ∀ i, UniformFiniteMomentEnvelope μ d₂ (S i))
    (hS₄ : ∀ i, UniformFiniteMomentEnvelope μ d₄ (S i))
    (hQ : ∀ i, UniformFiniteMomentEnvelope μ (d₄*d₄) (Q i))
    (hd₂ : ∀ k, MemLp (d₂ k) 2 μ) (hd₄ : ∀ k, MemLp (d₄ k) 4 μ)
    (κ : E → ℝ) {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (h₂ : ∀ k, lpNorm (d₂ k) 2 μ ≤ C₂*κ k) (h₄ : ∀ k, lpNorm (d₄ k) 4 μ ≤ C₄*κ k) :
    let Ssum := ∑ i,S i
    let Qsum := Ssum*Ssum+∑ i,(Q i-S i*S i)
    ∃ P₁ ≥ 0, ∃ P₂ ≥ 0, ∀ k,
      (Integrable (Ssum k) μ ∧ (∫ ω,|Ssum k ω| ∂μ) ≤ P₁*κ k) ∧
      (Integrable (Qsum k) μ ∧ (∫ ω,|Qsum k ω| ∂μ) ≤ P₂*(κ k)^2) := by
  intro Ssum Qsum
  have hS : UniformFiniteMomentEnvelope μ d₂ Ssum :=
    UniformFiniteMomentEnvelope.finset_sum Finset.univ d₂ S (fun i _ => hS₂ i)
  have hSum := (gaussian_grid_uniform_relative_score_envelopes d₄ S Q hS₄ hQ).2
  obtain ⟨a,_,ha⟩ := hS.integral_abs_le hd₂
  obtain ⟨b,_,hb⟩ := hSum.integral_abs_le_mul_fourth hd₄ hd₄
  refine ⟨lpNorm a 2 μ*C₂,mul_nonneg lpNorm_nonneg hC₂,lpNorm b 2 μ*C₄^2,mul_nonneg lpNorm_nonneg (sq_nonneg _),fun k =>
    ⟨⟨(ha k).1,(ha k).2.trans ?_⟩,⟨(hb k).1,(hb k).2.trans ?_⟩⟩⟩
  · exact (mul_le_mul_of_nonneg_left (h₂ k) lpNorm_nonneg).trans_eq (by ring)
  · have h₄' := pow_le_pow_left₀ lpNorm_nonneg (h₄ k) 2
    rw [sq, mul_pow] at h₄'
    exact (mul_le_mul_of_nonneg_left h₄' lpNorm_nonneg).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
