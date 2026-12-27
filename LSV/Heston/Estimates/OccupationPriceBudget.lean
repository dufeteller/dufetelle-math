/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Estimates.ConditionalBudgets
import LSV.IntegratedCalibratedRatioBudget

/-! Occupation power bounds for the calibrated price coefficient of the selected CIR laws. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues HestonPreparation

private theorem exp_rpow_eq (z c : ℝ) : Real.exp z ^ c = Real.exp (c*z) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

/-- Integrating the conditional estimate over time makes the initial inverse
order `s*b-1` sufficient for the price coefficient at power `s`. -/
theorem cir_price_occupation_power_budget
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (s a b : ℝ) (hs : 1 < s) (hab : a.HolderConjugate b) (hν : s*b < P.nu)
    (hinit : Integrable (fun z : ℝ × ℝ => z.2^(-(s*b-1))) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := regularized_coefficients A P n
      let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      let f := fun w => (d.wholeSpaceEffectiveVariance Q.density w)^s
      Integrable f Ω ∧ (∫ w, f w ∂Ω) ≤ B := by
  intro G
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsb : 1 < s*b := by
    nlinarith only [hs,mul_pos hs0 (sub_pos.mpr hab.symm.lt)]
  obtain ⟨N,hN,hneg⟩ :=
    cir_uniform_inverse_occupation_of_initial_moment A P μ hpos hprice (s*b) hsb hν hinit
  obtain ⟨U,hU,hposMom⟩ := cir_uniform_positive_moments A P μ hpos hprice hpositive
    (s*a) (mul_pos hs0 hab.pos)
  let C := (A.T*U)^(1/a) * N^(1/b)
  let V := A.amax^s
  have hV : 0 ≤ V := Real.rpow_nonneg (A.amin_pos.le.trans A.amin_le_amax) _
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (mul_nonneg A.T_pos.le hU) _)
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
  let v : (ℝ × ℝ) × ℝ → ℝ := fun w => Real.exp w.2
  let q := wholeSpaceFactorIntegral Q.density
  have hp : Integrable p π := he.integrable_comp_of_integrable Q.integrable
  have hpm : Measurable p := Q.measurable.comp e.measurable
  have hq : Measurable q := by
    change Measurable (fun tx : ℝ × ℝ => ∫ y, Q.density (tx.1,(tx.2,y)) ∂(volume : Measure ℝ))
    exact hpm.stronglyMeasurable.integral_prod_right'.measurable
  have hq0 : ∀ᵐ tx ∂τ.prod volume, 0 < q tx := (G n).fluxes.core.marginal_positive
  have hp0 : ∀ᵐ w ∂π, 0 ≤ p w := ae_of_all _ (fun w => Q.nonnegative (e w))
  have hv : Measurable v := measurable_snd.exp
  have hOcc := Q.occupation
  change Ω = σ.withDensity (fun w => ENNReal.ofReal (Q.density w)) at hOcc
  have hW (c : ℝ) : Integrable (fun w : (ℝ × ℝ) × ℝ => Real.exp (c*w.2)*p w) π ∧
      (∫ w, Real.exp (c*w.2)*p w ∂π) =
        ∫ w : ℝ × (ℝ × ℝ), Real.exp (c*w.2.2) ∂Ω := by
    have hh : Integrable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c*w.2.2)) Ω :=
      fixed_approximation_factor_exponential_occupation (G n) hpos c
    rw [hOcc,integrable_withDensity_iff Q.measurable.ennreal_ofReal
      (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))] at hh
    simp only [ENNReal.toReal_ofReal (Q.nonnegative _)] at hh
    refine ⟨he.integrable_comp_of_integrable hh, ?_⟩
    rw [hOcc, integral_withDensity_ofReal σ Q.density Q.measurable.aemeasurable
      (ae_of_all _ Q.nonnegative)]
    change (∫ w, (fun z : ℝ×(ℝ×ℝ) => Real.exp (c*z.2.2)*Q.density z) (e w) ∂π) = _
    rw [he.integral_comp' (fun z : ℝ × (ℝ × ℝ) => Real.exp (c*z.2.2)*Q.density z)]
    simp only [mul_comm]
  have hiPlus : Integrable (fun w => v w^(s*a)*p w) π := by
    simpa only [v,exp_rpow_eq] using (hW (s*a)).1
  have hInv (z c : ℝ) : (Real.exp z)⁻¹ ^ c = Real.exp (-c*z) := by
    rw [← Real.exp_neg,exp_rpow_eq,mul_neg,neg_mul]
  have hiMinus : Integrable (fun w => (v w)⁻¹ ^(s*b)*p w) π := by
    simpa only [v,hInv] using (hW (-(s*b))).1
  have hplusBound :
      (∫ w : ℝ × (ℝ × ℝ), Real.exp ((s*a)*w.2.2) ∂Ω) ≤ A.T*U := by
    have hi := fixed_approximation_factor_exponential_occupation (G n) hpos (s*a)
    rw [Measure.integral_compProd hi]
    calc
      _ ≤ ∫ _ : ℝ, U ∂τ := by
        apply integral_mono_of_nonneg
          (ae_of_all _ (fun t => integral_nonneg (fun _ => (Real.exp_pos _).le)))
          (integrable_const U)
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
          with t ht
        exact (hposMom n t ht).2
      _ = _ := by
        simp [τ,compactTimeMeasure, integral_const,measureReal_def,Real.volume_Icc,A.T_pos.le]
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
    simp only [v,exp_rpow_eq,hInv]
    rw [(hW (s*a)).2,(hW (-(s*b))).2]
    exact mul_le_mul
      (Real.rpow_le_rpow (integral_nonneg (fun _ => (Real.exp_pos _).le)) hplusBound (one_div_nonneg.mpr hab.pos.le))
      (Real.rpow_le_rpow (integral_nonneg (fun _ => (Real.exp_pos _).le)) (hneg n).2 (one_div_nonneg.mpr hab.symm.pos.le))
      (Real.rpow_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) _)
      (Real.rpow_nonneg (mul_nonneg A.T_pos.le hU) _)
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

/-- Joint logarithmic generator budget on the occupation measures of the
selected approximants. -/
def CIRGeneratorOccupationPowerBudgets
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (s : ℝ) : Prop :=
  let G := g0_approximation_family A P μ hpos hprice
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
    let Q := (G n).curve
    let d := regularized_coefficients A P n
    let Ω := compactTimeMeasure A.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
    let fA := fun w => (d.wholeSpaceEffectiveVariance Q.density w)^s
    let fb := fun w : ℝ × (ℝ × ℝ) => |d.b (w.1,w.2.2)|^s
    let fe := fun w : ℝ × (ℝ × ℝ) => (d.eta (w.1,w.2.2)^2)^s
    Integrable fA Ω ∧ Integrable fb Ω ∧ Integrable fe Ω ∧
      (∫ w, fA w ∂Ω) ≤ B ∧ (∫ w, fb w ∂Ω) ≤ B ∧ (∫ w, fe w ∂Ω) ≤ B

private theorem inverse_moment_of_le
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hi : Integrable (fun z : ℝ × ℝ => z.2^(-q)) (μ : Measure (ℝ × ℝ))) :
    Integrable (fun z : ℝ × ℝ => z.2^(-p)) (μ : Measure (ℝ × ℝ)) := by
  apply ((integrable_const (1:ℝ)).add hi).mono'
    (measurable_snd.pow_const _).aestronglyMeasurable
  filter_upwards [hpos] with z hz
  change ‖z.2^(-p)‖ ≤ 1+z.2^(-q)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
  by_cases h : z.2 ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hz h (neg_le_neg hpq)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (neg_nonpos.mpr hp)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hz.le _))

/-- A single initial inverse moment of any strictly positive order supplies
all three occupation power budgets at some common power above one. -/
theorem cir_generator_occupation_power_budgets_of_initial_moment
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (α : ℝ) (hα : 0 < α)
    (hinit : Integrable (fun z : ℝ × ℝ => z.2^(-α)) (μ : Measure (ℝ × ℝ))) :
    ∃ s > 1, CIRGeneratorOccupationPowerBudgets A P μ hpos hprice s := by
  let c := min (P.nu-1) α/2
  have hc : 0 < c := div_pos (lt_min (sub_pos.mpr P.one_lt_nu) hα) (by norm_num)
  let s := Real.sqrt (1+c)
  have hs : 1 < s := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ < s := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq : s*s = 1+c := by
    simpa only [pow_two] using Real.sq_sqrt (show 0 ≤ 1+c by positivity)
  have hcν : c < P.nu-1 := by
    have hh := min_le_left (P.nu-1) α
    change min (P.nu-1) α/2 < P.nu-1
    linarith [P.one_lt_nu]
  have hcα : c ≤ α := by
    have hh := min_le_right (P.nu-1) α
    change min (P.nu-1) α/2 ≤ α
    linarith
  have hssν : s*s < P.nu := by linarith
  have h₁ : s ≤ s*s := le_mul_of_one_le_right (zero_lt_one.trans hs).le hs.le
  let a := s/(s-1)
  have hab : a.HolderConjugate s := (holder_exponent_pair s hs).symm
  have hinit₁ := inverse_moment_of_le μ hpos (show 0 ≤ s-1 by linarith)
    (show s-1 ≤ α by linarith) hinit
  have hinit₂ := inverse_moment_of_le μ hpos (show 0 ≤ s*s-1 by linarith)
    (show s*s-1 ≤ α by linarith) hinit
  obtain ⟨Ba,hBa,ha⟩ := cir_price_occupation_power_budget A P μ hpos hprice hpositive
    s a s hs hab hssν hinit₂
  obtain ⟨By,hBy,hy⟩ := cir_factor_generator_power_budgets A P μ hpos hprice
    s hs (h₁.trans_lt hssν) hinit₁
  refine ⟨s,hs,Ba+By,add_nonneg hBa hBy,?_⟩
  intro n
  exact ⟨(ha n).1,(hy n).1,(hy n).2.1,(ha n).2.trans (le_add_of_nonneg_right hBy),
    (hy n).2.2.1.trans (le_add_of_nonneg_left hBa),(hy n).2.2.2.trans (le_add_of_nonneg_left hBa)⟩

end
end LSV.Heston
