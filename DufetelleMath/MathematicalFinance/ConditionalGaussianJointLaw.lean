/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ConditionalGaussianPathScores
import Mathlib.MeasureTheory.Integral.Pi

/-! Joint Gaussian return densities and integration of bounded Borel
payoffs in fixed return coordinates. -/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The product of the conditional Gaussian densities is the density
of the product return law with respect to the finite product of
Lebesgue measures. -/
theorem conditionalGaussian_jointLaw_withDensity
    {ι : Type*} [Fintype ι] (m σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) :
    let ν := Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2)))
    let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
    ν = (volume : Measure (ι → ℝ)).withDensity (fun r => ENNReal.ofReal (p r)) := by
  let v := fun i => Real.toNNReal ((σ i)^2)
  let f := fun i => gaussianPDFReal (m i) (v i)
  let p := fun r : ι → ℝ => ∏ i, f i (r i)
  have hv (i : ι) : v i ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos (hσ i))).ne'
  have hf (i : ι) : Integrable (f i) volume := integrable_gaussianPDFReal _ _
  have hp : Integrable p volume := Integrable.fintype_prod hf
  have hp₀ (r : ι → ℝ) : 0 ≤ p r :=
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  simp_rw [conditionalGaussianDensity_eq_gaussianPDFReal (hσ _)]
  change Measure.pi (fun i => gaussianReal (m i) (v i)) =
    (volume : Measure (ι → ℝ)).withDensity (fun r => ENNReal.ofReal (p r))
  apply Measure.pi_eq
  intro s hs
  let S := Set.univ.pi s
  have hS : MeasurableSet S := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hp.restrict
    (ae_of_all _ hp₀)]
  change ENNReal.ofReal (∫ z in S, p z ∂volume) = _
  have he : (volume : Measure (ι → ℝ)).restrict S =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) :=
    Measure.restrict_pi_pi _ _
  rw [he,show (∫ z, p z ∂Measure.pi (fun i => (volume : Measure ℝ).restrict (s i))) =
      ∏ i, ∫ z in s i, f i z from integral_fintype_prod_eq_prod f,
    ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg fun r => gaussianPDFReal_nonneg (m i) (v i) r)]
  congr 1 with i
  exact (gaussianReal_apply_eq_integral (m i) (hv i) (s i)).symm

/-- The conditional joint density is nonnegative and has integral one.
This is the normalization used for bounded measurable marks and
payoffs. -/
theorem conditionalGaussian_jointDensity_integral_one
    {ι : Type*} [Fintype ι] (m σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) :
    let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
    Integrable p volume ∧ (∫ r, p r ∂volume) = 1 := by
  let v := fun i => Real.toNNReal ((σ i)^2)
  let f := fun i => gaussianPDFReal (m i) (v i)
  have hv (i : ι) : v i ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos (hσ i))).ne'
  simp_rw [conditionalGaussianDensity_eq_gaussianPDFReal (hσ _)]
  change Integrable (fun r : ι → ℝ => ∏ i, f i (r i)) volume ∧
    (∫ r : ι → ℝ, ∏ i, f i (r i) ∂volume) = 1
  refine ⟨Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (m i) (v i)),?_⟩
  rw [integral_fintype_prod_volume_eq_prod f]
  simp only [f,integral_gaussianPDFReal_eq_one _ (hv _),Finset.prod_const_one]

/-- For a fixed conditional slice and any bounded Borel payoff, the
integral under the product law is the Lebesgue integral against the
joint density. -/
theorem conditionalGaussian_integral_payoff_eq_density
    {ι : Type*} [Fintype ι] (m σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) {Φ : (ι → ℝ) → ℝ}
    (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ r, |Φ r| ≤ B) :
    let ν := Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2)))
    let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
    Integrable (fun r => Φ r*p r) volume ∧
    (∫ r, Φ r ∂ν) = ∫ r, Φ r*p r ∂volume := by
  let ν := Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2)))
  let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
  have hpM : Measurable p := by
    unfold p conditionalGaussianDensity conditionalGaussianLogDensity
    fun_prop
  have hp₀ (r : ι → ℝ) : 0 ≤ p r := Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hpI : Integrable p volume := (conditionalGaussian_jointDensity_integral_one m σ hσ).1
  have hI : Integrable (fun r => Φ r*p r) volume := by
    apply (hpI.const_mul B).mono' (hΦ.mul hpM).aestronglyMeasurable
    exact ae_of_all _ fun r => by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp₀ r)]
      exact mul_le_mul_of_nonneg_right (hB r) (hp₀ r)
  refine ⟨hI,?_⟩
  change (∫ r, Φ r ∂ν) = _
  rw [show ν = _ from conditionalGaussian_jointLaw_withDensity m σ hσ,
    integral_withDensity_eq_integral_toReal_smul hpM.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    change (ENNReal.ofReal (p r)).toReal • Φ r = Φ r*p r
    rw [ENNReal.toReal_ofReal (hp₀ r),smul_eq_mul,mul_comm]


/-- An integrable observable under the conditional Gaussian product
law is integrable against its density, with equal integrals. -/
theorem conditionalGaussian_integrable_mul_density
    {ι : Type*} [Fintype ι] (m σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) {Φ : (ι → ℝ) → ℝ}
    (hΦ : Integrable Φ (Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2))))) :
    let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
    Integrable (fun r => Φ r*p r) volume ∧
    (∫ r, Φ r ∂Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2)))) =
      ∫ r, Φ r*p r ∂volume := by
  let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
  have hpM : Measurable p := by
    unfold p conditionalGaussianDensity conditionalGaussianLogDensity
    fun_prop
  have hp₀ (r : ι → ℝ) : 0 ≤ p r := Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hLaw : Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2))) =
      volume.withDensity (fun r => ENNReal.ofReal (p r)) := conditionalGaussian_jointLaw_withDensity m σ hσ
  have hFin : ∀ᵐ r ∂(volume : Measure (ι → ℝ)), ENNReal.ofReal (p r) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hLaw,integrable_withDensity_iff hpM.ennreal_ofReal hFin] at hΦ
  have he : (fun r => Φ r*(ENNReal.ofReal (p r)).toReal) =ᵐ[volume] fun r => Φ r*p r :=
    ae_of_all _ fun r => by
      change Φ r*(ENNReal.ofReal (p r)).toReal = Φ r*p r
      rw [ENNReal.toReal_ofReal (hp₀ r)]
  refine ⟨hΦ.congr he,?_⟩
  rw [hLaw,integral_withDensity_eq_integral_toReal_smul hpM.ennreal_ofReal hFin]
  apply integral_congr_ae
  filter_upwards [he] with r hr
  change (ENNReal.ofReal (p r)).toReal • Φ r = Φ r*p r
  rw [smul_eq_mul,mul_comm _ (Φ r)]
  exact hr

/-- The integrated absolute second variation bound (S) in Lebesgue
return coordinates, weighted by any bounded Borel payoff. -/
theorem conditionalGaussian_secondVariation_payoff_bound
    {ι : Type*} [Fintype ι] (m σ α β γ : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ r, |Φ r| ≤ B) :
    let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
    let z := fun (r : ι → ℝ) i => (r i-m i)/σ i
    let S := fun r => ∑ i, conditionalGaussianScore (z r i) 0 1 (α i) (β i)
    let L := fun r => ∑ i, conditionalGaussianScoreSlope (α i) (β i) (γ i) (z r i)
    let E := fun r => Φ r*p r*(S r^2+L r)
    Integrable E volume ∧
      (∫ r, |E r| ∂volume) ≤ B * ∑ i, (2*(α i)^2+8*(β i)^2+4*|α i*β i|+|γ i|) := by
  let ν := Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal ((σ i)^2)))
  let p := fun r : ι → ℝ => ∏ i, conditionalGaussianDensity (r i) (m i) (σ i)
  let z := fun (r : ι → ℝ) i => (r i-m i)/σ i
  let S := fun r => ∑ i, conditionalGaussianScore (z r i) 0 1 (α i) (β i)
  let L := fun r => ∑ i, conditionalGaussianScoreSlope (α i) (β i) (γ i) (z r i)
  let Q := fun r => S r^2+L r
  let E := fun r => Φ r*p r*Q r
  obtain ⟨hQ,hBound⟩ := conditionalGaussianJointDensity_secondVariation_returnLaw_bound m σ α β γ hσ
  have hProd : Integrable (fun r => Φ r*Q r) ν := by
    apply (hQ.abs.const_mul B).mono'
    · have hm : Measurable Q := by
        unfold Q S L z conditionalGaussianScore conditionalGaussianScoreSlope
        fun_prop
      exact (hΦ.mul hm).aestronglyMeasurable
    · apply ae_of_all
      intro r
      change ‖Φ r*Q r‖ ≤ B*|Q r|
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hB r) (abs_nonneg _)
  have hp₀ (r : ι → ℝ) : 0 ≤ p r := Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  obtain ⟨hI,_⟩ := conditionalGaussian_integrable_mul_density m σ hσ hProd
  obtain ⟨_,hAbs⟩ := conditionalGaussian_integrable_mul_density m σ hσ hProd.abs
  have he : E = (fun r => (Φ r*Q r)*p r) := by
    funext r
    dsimp only [E]
    ring
  change Integrable E volume ∧ (∫ r, |E r| ∂volume) ≤ _
  refine ⟨by simpa only [he] using hI,?_⟩
  have hAbsEq (r : ι → ℝ) : |E r| = |Φ r*Q r| *p r := by
    rw [he]
    change |(Φ r*Q r)*p r| = |Φ r*Q r| *p r
    rw [abs_mul,abs_of_nonneg (hp₀ r)]
  rw [show (∫ r, |E r| ∂volume) = ∫ r, |Φ r*Q r| *p r ∂volume from
    integral_congr_ae (ae_of_all _ hAbsEq)]
  rw [← hAbs]
  refine (integral_mono hProd.abs (hQ.abs.const_mul B)
    (fun r => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB r) (abs_nonneg _))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hBound hB₀

/-- A jointly measurable payoff of the factor paths and their
conditionally Gaussian returns can be integrated in fixed return
coordinates against the product Gaussian density. -/
theorem conditionalGaussian_mixture_integral_payoff_eq_density
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m σ : Ω → ι → ℝ)
    (hm : Measurable m) (hσm : Measurable σ) (hσ : ∀ ω i, 0 < σ ω i)
    {Φ : Ω × (ι → ℝ) → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ z, |Φ z| ≤ B) :
    let P := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let r := fun (z : Ω × (ι → ℝ)) i => m z.1 i+σ z.1 i*z.2 i
    let p := fun (z : Ω × (ι → ℝ)) =>
      ∏ i, conditionalGaussianDensity (z.2 i) (m z.1 i) (σ z.1 i)
    Integrable (fun z => Φ z*p z) (μ.prod volume) ∧
    (∫ z, Φ (z.1,r z) ∂μ.prod P) = ∫ z, Φ z*p z ∂μ.prod volume := by
  let P := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let r := fun (z : Ω × (ι → ℝ)) i => m z.1 i+σ z.1 i*z.2 i
  let p := fun (z : Ω × (ι → ℝ)) =>
    ∏ i, conditionalGaussianDensity (z.2 i) (m z.1 i) (σ z.1 i)
  let F := fun z => Φ (z.1,r z)
  let G := fun z => Φ z*p z
  have hm' (i : ι) : Measurable (fun (z : Ω × (ι → ℝ)) => m z.1 i) :=
    (measurable_pi_apply i).comp (hm.comp measurable_fst)
  have hσ' (i : ι) : Measurable (fun (z : Ω × (ι → ℝ)) => σ z.1 i) :=
    (measurable_pi_apply i).comp (hσm.comp measurable_fst)
  have hx (i : ι) : Measurable (fun (z : Ω × (ι → ℝ)) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hr : Measurable r := measurable_pi_iff.2 fun i => (hm' i).add ((hσ' i).mul (hx i))
  have hp : Measurable p := by
    apply Finset.measurable_fun_prod
    intro i _
    unfold conditionalGaussianDensity conditionalGaussianLogDensity
    have hX := (((hx i).sub (hm' i)).div (hσ' i)).pow_const (2:ℕ)
    exact ((measurable_const.sub (Real.measurable_log.comp (hσ' i))).sub (hX.div_const 2)).exp
  have hFM : Measurable F := hΦ.comp (measurable_fst.prodMk hr)
  have hGM : Measurable G := hΦ.mul hp
  have hFI : Integrable F (μ.prod P) :=
    (integrable_const B).mono' hFM.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [F,Real.norm_eq_abs] using hB (z.1,r z))
  have hSlice (ω : Ω) :
      Integrable (fun z => G (ω,z)) volume ∧
        (∫ z, F (ω,z) ∂P) = ∫ z, G (ω,z) ∂volume := by
    let h := fun z => Φ (ω,z)
    have hh : Measurable h := hΦ.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hi,he⟩ := conditionalGaussian_integral_payoff_eq_density (m ω) (σ ω) (hσ ω)
      hh (fun z => hB (ω,z))
    refine ⟨hi,?_⟩
    have hMap := conditionalGaussian_locationScale_productLaw (m ω) (σ ω)
    have hm : (∫ z, h z ∂P.map (fun z => r (ω,z))) = ∫ z, h (r (ω,z)) ∂P :=
      integral_map (hr.comp (measurable_const.prodMk measurable_id)).aemeasurable hh.aestronglyMeasurable
    change (∫ z, h (r (ω,z)) ∂P) = _
    rw [← hm,show P.map (fun z => r (ω,z)) = _ from hMap]
    exact he
  have hGI : Integrable G (μ.prod volume) := by
    apply (integrable_prod_iff hGM.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun ω => (hSlice ω).1,?_⟩
    apply (integrable_const B).mono' hGM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro ω
    obtain ⟨hi,he⟩ := conditionalGaussian_jointDensity_integral_one (m ω) (σ ω) (hσ ω)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ z : ι → ℝ, B*p (ω,z) ∂volume := by
        apply integral_mono (hSlice ω).1.norm (hi.const_mul B)
        intro z
        have hp₀ : 0 ≤ p (ω,z) := Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
        change ‖Φ (ω,z)*p (ω,z)‖ ≤ B*p (ω,z)
        rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hp₀]
        exact mul_le_mul_of_nonneg_right (hB (ω,z)) hp₀
      _ = B := by rw [integral_const_mul,show (∫ z, p (ω,z) ∂volume) = 1 from he,mul_one]
  refine ⟨hGI,?_⟩
  change (∫ z, F z ∂μ.prod P) = ∫ z, G z ∂μ.prod volume
  rw [integral_prod F hFI,integral_prod G hGI]
  exact integral_congr_ae (ae_of_all _ fun ω => (hSlice ω).2)

/-- Independently sampled standard Gaussian return innovations and a
factor mark with its own law produce the fixed-coordinate mixture
formula for every bounded Borel payoff. -/
theorem integral_payoff_of_independent_gaussian_return_innovations
    {ι Γ Ω : Type*} [Fintype ι] [MeasurableSpace Γ] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Γ) [IsProbabilityMeasure μ]
    {X : Ω → Γ} {Z : Ω → ι → ℝ}
    (hX : HasLaw X μ P) (hZ : HasLaw Z (Measure.pi (fun _ : ι => gaussianReal 0 1)) P)
    (hXZ : X ⟂ᵢ[P] Z)
    (m σ : Γ → ι → ℝ) (hm : Measurable m) (hσm : Measurable σ) (hσ : ∀ x i, 0 < σ x i)
    {Φ : Γ × (ι → ℝ) → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ z, |Φ z| ≤ B) :
    (∫ ω, Φ (X ω,fun i => m (X ω) i+σ (X ω) i*Z ω i) ∂P) =
      ∫ z, Φ z*(∏ i, conditionalGaussianDensity (z.2 i) (m z.1 i) (σ z.1 i)) ∂μ.prod volume := by
  let r := fun (z : Γ × (ι → ℝ)) i => m z.1 i+σ z.1 i*z.2 i
  let F := fun z => Φ (z.1,r z)
  have hr : Measurable r := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp (hm.comp measurable_fst)).add
      (((measurable_pi_apply i).comp (hσm.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd))
  have hFm : Measurable F := hΦ.comp (measurable_fst.prodMk hr)
  have h := (hXZ.hasLaw_prod hX hZ).integral_comp hFm.aestronglyMeasurable
  change (∫ ω, F (X ω,Z ω) ∂P) = _ at h
  rw [h]
  exact (conditionalGaussian_mixture_integral_payoff_eq_density μ m σ hm hσm hσ hΦ hB).2

end DufetelleMath.MathematicalFinance
