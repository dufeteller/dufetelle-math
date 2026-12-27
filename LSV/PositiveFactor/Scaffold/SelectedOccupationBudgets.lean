/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.IntegratedDefect
import LSV.PositiveFactor.Scaffold.SelectedPathTightness
import LSV.IntegratedCalibratedRatioBudget

/-! exterior occupation estimates from signed primitive moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
/-- Integrate any nonnegative two-exponential envelope on the selected
occupation. Both orders are strictly greater than -nu. -/
theorem PositiveInput.selected_envelope_budget (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (r₁ r₂ C : ℝ) (hr₁ : -P.nu < r₁) (hr₂ : -P.nu < r₂) (hC : 0 ≤ C)
    (f : ℕ → CoefficientSpace → ℝ) (hf : ∀ n, Measurable (f n))
    (hdom : ∀ n t, t ∈ Icc 0 A.T → ∀ z : ℝ × ℝ,
      0 ≤ f n (t,z) ∧ f n (t,z) ≤ C*(Real.exp (r₁*z.2)+Real.exp (r₂*z.2))) :
    let G := F.selected μ I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (f n) Ω ∧ (∫ w, f n w ∂Ω) ≤ B := by
  intro G
  obtain ⟨U,hU,hu⟩ := F.selected_signed_moments μ I hDer r₁ hr₁
  obtain ⟨V,hV,hv⟩ := F.selected_signed_moments μ I hDer r₂ hr₂
  refine ⟨C*(A.T*U+A.T*V),by have := A.T_pos; positivity,?_⟩
  intro n Q Ω
  let g := fun w : CoefficientSpace => Real.exp (r₁*w.2.2)
  let h := fun w : CoefficientSpace => Real.exp (r₂*w.2.2)
  have hgauss := positive_clipped_gaussian μ I.factor_pos n
  have hg := curve_factor_exponential_occupation Q (by norm_num) hgauss r₁
  have hh := curve_factor_exponential_occupation Q (by norm_num) hgauss r₂
  have hd : Integrable (fun w => C*(g w+h w)) Ω := (hg.add hh).const_mul C
  have ht : ∀ᵐ w ∂Ω, w.1 ∈ Icc 0 A.T := by
    apply Measure.ae_compProd_of_ae_fst _ measurableSet_Icc
    exact ae_restrict_mem measurableSet_Icc
  have hbd : ∀ᵐ w ∂Ω, 0 ≤ f n w ∧ f n w ≤ C*(g w+h w) :=
    ht.mono (fun w hw => hdom n w.1 hw w.2)
  have hi : Integrable (f n) Ω := hd.mono' (hf n).aestronglyMeasurable
    (hbd.mono (fun w hw => (Real.norm_of_nonneg hw.1).trans_le hw.2))
  refine ⟨hi,(integral_mono_ae hi hd (hbd.mono (fun _ hw => hw.2))).trans ?_⟩
  have hg' : Integrable g Ω := hg
  have hh' : Integrable h Ω := hh
  rw [integral_const_mul,integral_add hg' hh']
  exact mul_le_mul_of_nonneg_left (add_le_add
    (curve_occupation_exponential_bound Q (by norm_num) hgauss r₁ U (fun t ht => (hu n t ht).2))
    (curve_occupation_exponential_bound Q (by norm_num) hgauss r₂ V (fun t ht => (hv n t ht).2))) hC

/-- Outer, not periodic, normalized variance powers. -/
theorem PositiveInput.selected_variance_power_budget (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (q : ℝ) (hq : 0 ≤ q) (hν : q*P.omega < P.nu) :
    let G := F.selected μ I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (fun w => Real.exp ((F.coefficients n).ell w)^q) Ω ∧
      (∫ w, Real.exp ((F.coefficients n).ell w)^q ∂Ω) ≤ B := by
  apply F.selected_envelope_budget μ I hDer (q*P.mv) (-(q*P.omega)) (Real.exp (q*P.logUpper))
    (by linarith [P.nu_gt_one,mul_nonneg hq P.mv_nonneg]) (by linarith) (Real.exp_pos _).le
    (fun n w => Real.exp ((F.coefficients n).ell w)^q)
    (fun n => ((F.coefficients n).ell_measurable.exp).pow_const _)
  intro n t ht z
  refine ⟨Real.rpow_nonneg (Real.exp_pos _).le _,?_⟩
  apply positive_asymmetric_power_envelope _ _ _ _ _ _ hq
  change F.logV (t,z) ≤ P.logUpper+P.mv*max z.2 0+P.omega*max (-z.2) 0
  linarith only [(F.logV_bounds t ht z.1 z.2).2]

theorem PositiveInput.selected_inverse_variance_power_budget (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (q : ℝ) (hq : 0 ≤ q) (hν : q*P.gamma < P.nu) :
    let G := F.selected μ I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (fun w => (Real.exp ((F.coefficients n).ell w))⁻¹ ^q) Ω ∧
      (∫ w, (Real.exp ((F.coefficients n).ell w))⁻¹ ^q ∂Ω) ≤ B := by
  apply F.selected_envelope_budget μ I hDer (q*P.mMinus) (-(q*P.gamma)) (Real.exp (q*P.logLower))
    (by linarith [P.nu_gt_one,mul_nonneg hq P.mMinus_nonneg]) (by linarith) (Real.exp_pos _).le
    (fun n w => (Real.exp ((F.coefficients n).ell w))⁻¹ ^q)
    (fun n => (measurable_inv.comp (F.coefficients n).ell_measurable.exp).pow_const _)
  intro n t ht z
  rw [← Real.exp_neg]
  refine ⟨Real.rpow_nonneg (Real.exp_pos _).le _,?_⟩
  apply positive_asymmetric_power_envelope _ _ _ _ _ _ hq
  change -F.logV (t,z) ≤ P.logLower+P.mMinus*max z.2 0+P.gamma*max (-z.2) 0
  linarith only [(F.logV_bounds t ht z.1 z.2).1]

/-- No moment at the endpoint nu is used. -/
theorem PositiveInput.selected_factor_power_budget (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (s : ℝ) (hs : 1 < s) (hν : s < P.nu) :
    let G := F.selected μ I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      Integrable (fun w => |d.b (w.1,w.2.2)|^s) Ω ∧
      Integrable (fun w => (d.eta (w.1,w.2.2)^2)^s) Ω ∧
      (∫ w, |d.b (w.1,w.2.2)|^s ∂Ω) ≤ B ∧
      (∫ w, (d.eta (w.1,w.2.2)^2)^s ∂Ω) ≤ B := by
  intro G
  let K := 1+2*P.Cmu+P.sPlus^2
  have hK : 0 < K := by dsimp [K]; nlinarith [P.Cmu_nonneg,sq_nonneg P.sPlus]
  have hs0 : 0 ≤ s := by linarith
  have hdom (u z : ℝ) (hu : 0 ≤ u) (hb : u ≤ K*Real.exp (max (-z) 0)) :
      u^s ≤ K^s*(Real.exp (0*z)+Real.exp ((-s)*z)) := by
    apply (Real.rpow_le_rpow hu hb hs0).trans
    rw [Real.mul_rpow hK.le (Real.exp_pos _).le,positive_exp_rpow]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK.le _)
    rw [zero_mul,Real.exp_zero]
    by_cases hz : 0 ≤ -z
    · rw [max_eq_left hz,show s*(-z)=(-s)*z by ring]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_right (le_of_not_ge hz),mul_zero,Real.exp_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hb (n : ℕ) (t : ℝ) (ht : t∈Icc 0 A.T) (z : ℝ) :
      |F.logDrift n (t,z)| ≤ K*Real.exp (max (-z) 0) := by
    have hb' := positiveLogDrift_abs (F.mu (t,Real.exp z)) (F.s (t,Real.exp z))
      P.sPlus P.Cmu (epsilon n) z (epsilon_pos n).le (F.s_pos t ht _ (Real.exp_pos z)).le
      (F.P2_values t ht _ (Real.exp_pos z)).2 P.Cmu_nonneg (F.P1 t ht _ (Real.exp_pos z)).2
    have h₁ := Real.one_le_exp (le_max_right (-z) 0)
    have h₂ := Real.exp_le_exp.mpr (le_max_left (-z) 0)
    change |F.logDrift n (t,z)| ≤ P.Cmu+(P.Cmu+P.sPlus^2/2)*Real.exp (-z) at hb'
    apply hb'.trans
    dsimp [K]
    have hC : 0 ≤ P.Cmu + P.sPlus ^ 2 / 2 :=
      add_nonneg P.Cmu_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    nlinarith only [mul_le_mul_of_nonneg_left h₁ P.Cmu_nonneg,
      mul_le_mul_of_nonneg_left h₂ hC,
      mul_nonneg (sq_nonneg P.sPlus) (Real.exp_pos (max (-z) 0)).le,h₁]
  have he (n : ℕ) (t : ℝ) (ht : t∈Icc 0 A.T) (z : ℝ) :
      F.logEta n (t,z)^2 ≤ K*Real.exp (max (-z) 0) := by
    have h := positiveLogEta_sq_upper (F.s (t,Real.exp z)) P.sPlus (epsilon n) (Real.exp z)
      (Real.exp_pos z) (epsilon_pos n).le (F.s_pos t ht _ (Real.exp_pos z)).le
      (F.P2_values t ht _ (Real.exp_pos z)).2
    change F.logEta n (t,z)^2 ≤ P.sPlus^2/Real.exp z at h
    rw [div_eq_mul_inv,← Real.exp_neg] at h
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_left (-z) 0)) (sq_nonneg P.sPlus)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    dsimp [K]; linarith [P.Cmu_nonneg]
  obtain ⟨B,hB,hb'⟩ := F.selected_envelope_budget μ I hDer 0 (-s) (K^s)
    (by linarith [P.nu_gt_one]) (by linarith) (Real.rpow_nonneg hK.le _)
    (fun n w => |(F.coefficients n).b (w.1,w.2.2)|^s)
    (fun n => by
      have hm : Measurable (fun w : CoefficientSpace => (F.coefficients n).b (w.1,w.2.2)) :=
        (F.coefficients n).b_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
      simpa only [Real.norm_eq_abs] using hm.norm.pow_const s)
    (fun n t ht z => ⟨Real.rpow_nonneg (abs_nonneg _) _,hdom _ _ (abs_nonneg _) (hb n t ht z.2)⟩)
  obtain ⟨D,hD,he'⟩ := F.selected_envelope_budget μ I hDer 0 (-s) (K^s)
    (by linarith [P.nu_gt_one]) (by linarith) (Real.rpow_nonneg hK.le _)
    (fun n w => ((F.coefficients n).eta (w.1,w.2.2)^2)^s)
    (fun n => (((F.coefficients n).eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2).pow_const _)
    (fun n t ht z => ⟨Real.rpow_nonneg (sq_nonneg _) _,hdom _ _ (sq_nonneg _) (he n t ht z.2)⟩)
  exact ⟨B+D,add_nonneg hB hD,fun n => ⟨(hb' n).1,(he' n).1,
    (hb' n).2.trans (le_add_of_nonneg_right hD),(he' n).2.trans (le_add_of_nonneg_left hB)⟩⟩
theorem PositiveInput.selected_price_power_budget
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (s a b : ℝ) (hs : 1 < s) (hab : a.HolderConjugate b)
    (hPlus : (s*a)*P.omega < P.nu) (hMinus : (s*b)*P.gamma < P.nu) :
    let G := F.selected μ I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      let f := fun w => (d.wholeSpaceEffectiveVariance Q.density w)^s
      Integrable f Ω ∧ (∫ w, f w ∂Ω) ≤ B := by
  intro G
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨U,hU,hposMom⟩ := F.selected_variance_power_budget μ I hDer (s*a) (mul_nonneg hs0.le hab.pos.le) hPlus
  obtain ⟨N,hN,hneg⟩ := F.selected_inverse_variance_power_budget μ I hDer (s*b) (mul_nonneg hs0.le hab.symm.pos.le) hMinus
  let C := U^(1/a) * N^(1/b)
  let V := A.amax^s
  have hV : 0 ≤ V := Real.rpow_nonneg (A.amin_pos.le.trans A.amin_le_amax) _
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (hU) _)
    (Real.rpow_nonneg hN _)
  refine ⟨V*C,mul_nonneg hV hC,?_⟩
  intro n Q d Ω f
  let τ := compactTimeMeasure A.T
  let π := (τ.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)
  let σ := τ.prod (volume : Measure (ℝ × ℝ))
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e π σ := by
    rw [show σ = τ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ)) by
      rw [← Measure.volume_eq_prod]]
    exact measurePreserving_prodAssoc _ _ _
  let p := Q.density ∘ e
  let v : (ℝ × ℝ) × ℝ → ℝ := fun w => Real.exp (d.ell (e w))
  let q := wholeSpaceFactorIntegral Q.density
  have hp : Integrable p π := he.integrable_comp_of_integrable Q.integrable
  have hpm : Measurable p := Q.measurable.comp e.measurable
  have hq : Measurable q := by
    change Measurable (fun tx : ℝ × ℝ => ∫ y, Q.density (tx.1,(tx.2,y)) ∂(volume : Measure ℝ))
    exact hpm.stronglyMeasurable.integral_prod_right'.measurable
  have hq0 : ∀ᵐ tx ∂τ.prod volume, 0 < q tx := (G n).fluxes.core.marginal_positive
  have hp0 : ∀ᵐ w ∂π, 0 ≤ p w := ae_of_all _ (fun w => Q.nonnegative (e w))
  have hv : Measurable v := (d.ell_measurable.comp e.measurable).exp
  have hOcc := Q.occupation
  change Ω = σ.withDensity (fun w => ENNReal.ofReal (Q.density w)) at hOcc
  have hW (g : CoefficientSpace → ℝ) (hg : Measurable g) (hi : Integrable g Ω) :
      Integrable (fun w => g (e w)*p w) π ∧
      (∫ w,g (e w)*p w ∂π) = ∫ w,g w ∂Ω := by
    rw [hOcc,integrable_withDensity_iff Q.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hi
    simp only [ENNReal.toReal_ofReal (Q.nonnegative _)] at hi
    refine ⟨he.integrable_comp_of_integrable hi,?_⟩
    rw [hOcc,integral_withDensity_ofReal σ Q.density Q.measurable.aemeasurable
      (ae_of_all _ Q.nonnegative)]
    change (∫ w, (fun z : CoefficientSpace => g z*Q.density z) (e w) ∂π) = _
    rw [he.integral_comp' (fun z : CoefficientSpace => g z*Q.density z)]
    simp only [mul_comm]
  have hP := hW (fun w => Real.exp (d.ell w)^(s*a)) (d.ell_measurable.exp.pow_const _) (hposMom n).1
  have hN := hW (fun w => (Real.exp (d.ell w))⁻¹ ^(s*b))
    ((measurable_inv.comp d.ell_measurable.exp).pow_const _) (hneg n).1
  have hiPlus : Integrable (fun w => v w^(s*a)*p w) π := hP.1
  have hiMinus : Integrable (fun w => (v w)⁻¹ ^(s*b)*p w) π := hN.1
  have h := integrated_calibrated_ratio_budget (μ := τ.prod volume) (ν := volume)
    p v q s a b hs.le hab hp hp0 hpm hv hq (fun _ => Real.exp_pos _) hq0
    (ae_of_all _ (fun _ => rfl)) hiPlus hiMinus
  let m := Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p v q
  let M := d.wholeSpaceConditionalMoment Q.density
  have hM : M =ᵐ[τ.prod volume] m := (G n).fluxes.core.conditional_identification
  let R := fun w : (ℝ × ℝ) × ℝ => (v w / M w.1)^s
  have hR : Integrable (fun w => R w*p w) π ∧ (∫ w, R w*p w ∂π) ≤ C := by
    have hMe : ∀ᵐ w ∂π, m w.1 = M w.1 := Measure.quasiMeasurePreserving_fst.ae hM.symm
    have hE : (fun w => (v w/m w.1)^s*p w) =ᵐ[π] fun w => R w*p w := by
      filter_upwards [hMe] with w hw
      dsimp [R]
      rw [hw]
    refine ⟨h.1.congr hE,?_⟩
    rw [← integral_congr_ae hE]
    refine h.2.2.1.trans ?_
    change (∫ w,v w^(s*a)*p w ∂π)^(1/a)*
      (∫ w,(v w)⁻¹ ^(s*b)*p w ∂π)^(1/b) ≤ C
    rw [hP.2,hN.2]
    exact mul_le_mul
      (Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (Real.exp_pos _).le _))
        (hposMom n).2 (one_div_nonneg.mpr hab.pos.le))
      (Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) _))
        (hneg n).2 (one_div_nonneg.mpr hab.symm.pos.le))
      (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) _)) _)
      (Real.rpow_nonneg hU _)
  have hG : Measurable (d.wholeSpaceEffectiveVariance Q.density) :=
    ((d.a_measurable.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      d.ell_measurable.exp).div ((G n).fluxes.core.conditional_measurable.comp
        (measurable_fst.prodMk measurable_snd.fst))
  have hf : Measurable f := hG.pow_const _
  have ht : ∀ᵐ w ∂π, w.1.1 ∈ Icc 0 A.T :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc))
  have hpt : ∀ᵐ w ∂π, 0 ≤ f (e w)*p w ∧ f (e w)*p w ≤ V*(R w*p w) := by
    filter_upwards [ht] with w ht
    have ha := d.a_bounds w.1.1 ht w.1.2
    have ha0 : 0 ≤ d.a w.1 := A.amin_pos.le.trans ha.1
    have hw : 0 ≤ v w / M w.1 := div_nonneg (Real.exp_pos _).le
      ((G n).fluxes.core.conditional_positive _).le
    have hF : f (e w) = (d.a w.1)^s * R w := by
      change ((d.a w.1 * v w)/M w.1)^s = _
      rw [mul_div_assoc,Real.mul_rpow ha0 hw]
    refine ⟨?_,?_⟩
    · rw [hF]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg hw _)) (Q.nonnegative (e w))
    · rw [hF,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha0 ha.2 hs0.le)
          (Real.rpow_nonneg hw _)) (Q.nonnegative (e w))
  have hdom := hR.1.const_mul V
  have hcomp : Integrable (fun w => f (e w)*p w) π := by
    apply hdom.mono' (((hf.comp e.measurable).mul hpm).aestronglyMeasurable)
    exact hpt.mono (fun w h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hi : Integrable (fun w => f w * Q.density w) σ :=
    (he.integrable_comp_emb e.measurableEmbedding).mp hcomp
  refine ⟨?_,?_⟩
  · rw [hOcc,integrable_withDensity_iff Q.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [ENNReal.toReal_ofReal (Q.nonnegative _)] using hi
  · rw [hOcc,integral_withDensity_ofReal σ Q.density Q.measurable.aemeasurable
      (ae_of_all _ Q.nonnegative)]
    conv_lhs => arg 2; ext w; rw [mul_comm]
    rw [← he.integral_comp' (fun w => f w * Q.density w)]
    have hmono := integral_mono_ae hcomp hdom (hpt.mono (fun _ h => h.2))
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hR.2 hV)

/-- M2/M3 exponent for tightness, with no stronger inverse moment. -/
theorem PositiveInput.selected_generator_power_budget (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) :
    ∃ s > 1, PositiveGeneratorPowerBudget F μ I hDer s := by
  obtain ⟨s,hs,hsν,hsg'⟩ := common_exponent P.nu P.gamma P.omega P.gamma_nonneg P.omega_nonneg P.threshold
  obtain ⟨u,v,huv,hu,hv⟩ := positive_conditional_holder P.nu P.gamma P.omega s
    (by linarith [P.nu_gt_one]) P.gamma_nonneg P.omega_nonneg hs hsg'
  obtain ⟨Ba,hBa,ha⟩ := F.selected_price_power_budget μ I hDer s u v hs huv
    (by simpa only [mul_comm] using hu) (by simpa only [mul_comm] using hv)
  obtain ⟨By,hBy,hy⟩ := F.selected_factor_power_budget μ I hDer s hs hsν
  refine ⟨s,hs,Ba+By,add_nonneg hBa hBy,?_⟩
  intro n
  exact ⟨(ha n).1,(hy n).1,(hy n).2.1,(ha n).2.trans (le_add_of_nonneg_right hBy),
    (hy n).2.2.1.trans (le_add_of_nonneg_left hBa),(hy n).2.2.2.trans (le_add_of_nonneg_left hBa)⟩

theorem PositiveInput.selected_tight (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) :
    IsTightMeasureSet (range (fun n =>
      (positiveSelectedPathLaw (F.selected μ I hDer n) : Measure (PositivePath A.T)))) := by
  obtain ⟨s,hs,h⟩ := F.selected_generator_power_budget μ I hDer
  exact F.selected_path_laws_isTight μ I hDer s hs h

end
end LSV.PositiveFactor.Scaffold
