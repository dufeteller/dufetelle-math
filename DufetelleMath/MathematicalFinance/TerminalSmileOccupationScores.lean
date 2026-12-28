/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSpotOccupationPotential
import Foundations.Probability.OccupationFactorialBudget
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic

/-! Conditional occupation and Gaussian transport score bounds up to the fixing. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability
/-- A bounded nonnegative potential and a martingale increment identity
give the first future occupation budget on every earlier event. -/
theorem occupationTail_firstMoment_of_bounded_martingale_potential
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω))
    {M Φ A : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ) {T C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ t, Integrable (Φ t) μ)
    (hΦBounds : ∀ t, ∀ᵐ w ∂μ, Φ t w ∈ Icc (0:ℝ) C)
    (hA : ∀ t ≤ T, 0 ≤ᵐ[μ] A t)
    (hEq : ∀ t ≤ T, A t =ᵐ[μ] (M T-M t)+(Φ t-Φ T)) :
    ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, ENNReal.ofReal (A t w) ∂μ) ≤ ENNReal.ofReal C*μ s := by
  intro t ht s hs
  have hs₀ := ℱ.le t s hs
  have hI : Integrable (A t) μ := (((hM.integrable T).sub (hM.integrable t)).add
    ((hΦ t).sub (hΦ T))).congr (hEq t ht).symm
  have hRestrict : μ.restrict s ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have hEqS := (hEq t ht).filter_mono hRestrict.ae_le
  have hNN : 0 ≤ᵐ[μ.restrict s] A t := hRestrict.ae_le (hA t ht)
  have hMInt := hM.setIntegral_eq ht hs
  have hBound : (∫ w in s, A t w ∂μ) ≤ C*μ.real s := by
    rw [integral_congr_ae hEqS,integral_add',
      integral_sub' (hM.integrable T).integrableOn (hM.integrable t).integrableOn,
      ← hMInt,sub_self,zero_add]
    · rw [mul_comm C,← smul_eq_mul,← setIntegral_const]
      exact integral_mono_ae (((hΦ t).sub (hΦ T)).integrableOn) (integrable_const _) (by
        filter_upwards [(hΦBounds t).filter_mono hRestrict.ae_le,
          (hΦBounds T).filter_mono hRestrict.ae_le] with w hw hv
        exact (sub_le_self _ hv.1).trans hw.2)
    · exact ((hM.integrable T).sub (hM.integrable t)).integrableOn
    · exact ((hΦ t).sub (hΦ T)).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hI.integrableOn hNN]
  refine (ENNReal.ofReal_le_ofReal hBound).trans_eq ?_
  rw [ENNReal.ofReal_mul hC,Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ s)]

/-- Under the occupation potential martingale, the first conditional
budget is twice the integral of the nonnegative spatial occupation
weight. -/
theorem logSpotOccupationPotential_tail_firstMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω))
    (w : ℝ → ℝ) (hw : Continuous w) (hwS : HasCompactSupport w) (hw₀ : ∀ x, 0 ≤ w x)
    {M X A : ℝ → Ω → ℝ} (hM : Martingale M ℱ μ) (hX : ∀ t, Measurable (X t)) {T : ℝ}
    (hA : ∀ t ≤ T, 0 ≤ᵐ[μ] A t)
    (hEq : ∀ t ≤ T, A t =ᵐ[μ] (M T-M t)+
      ((fun ω => logSpotOccupationPotential w (X t ω))-(fun ω => logSpotOccupationPotential w (X T ω)))) :
    ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ ω in s, ENNReal.ofReal (A t ω) ∂μ) ≤ ENNReal.ofReal (2*∫ x, w x)*μ s := by
  let C := 2*∫ x,w x
  let Φ := fun t ω => logSpotOccupationPotential w (X t ω)
  have hBound (t : ℝ) (ω : Ω) : Φ t ω ∈ Icc (0:ℝ) C :=
    logSpotOccupationPotential_bounds w hw hwS hw₀ (X t ω)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (integral_nonneg hw₀)
  have hCont : Continuous (logSpotOccupationPotential w) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_logSpotOccupationPotential w hw hwS x).continuousAt
  have hI (t : ℝ) : Integrable (Φ t) μ :=
    Integrable.of_bound (C := C) (hCont.measurable.comp (hX t)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hBound t ω).1]
        exact (hBound t ω).2)
  exact occupationTail_firstMoment_of_bounded_martingale_potential μ ℱ hM hC hI
    (fun t => ae_of_all _ (hBound t)) hA hEq

private theorem lintegral_half_power_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {F : Ω → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ w, F w^(1/2:ℝ) ∂μ) ≤
      (∫⁻ w, F w ∂μ)^(1/2:ℝ)*(μ Set.univ)^(1/2:ℝ) := by
  have hHalf (x : ℝ≥0∞) : (x^(1/2:ℝ))^(2:ℝ) = x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (f := fun w => F w^(1/2:ℝ)) (g := fun _ => 1)
    (hF.pow_const _).aemeasurable aemeasurable_const
  simpa only [Pi.mul_apply,mul_one,hHalf,ENNReal.one_rpow,lintegral_const,one_mul] using h

/-- The uniform conditional square bound on a score envelope also
gives a conditional first-moment bound, with its square-root constant. -/
theorem terminalSmile_preWindow_envelope_firstMoment
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    {P : Ω → ℝ≥0∞} (hP : Measurable[m₀] P) {C : ℝ≥0∞}
    (hC : ∀ s : Set Ω, MeasurableSet[m] s →
      (∫⁻ w in s, (P w)^2 ∂μ) ≤ C*μ s) :
    ∀ s : Set Ω, MeasurableSet[m] s → (∫⁻ w in s, P w ∂μ) ≤ C^(1/2:ℝ)*μ s := by
  intro s hs
  have hPow (x : ℝ≥0∞) : (x^2)^(1/2:ℝ) = x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have h := lintegral_half_power_le (μ.restrict s) (hP.pow_const (2:ℕ))
  rw [Measure.restrict_apply_univ] at h
  simp only [hPow] at h
  refine h.trans ?_
  calc
    _ ≤ (C*μ s)^(1/2:ℝ)*(μ s)^(1/2:ℝ) := by gcongr; exact hC s hs
    _ = _ := by
      have he := ENNReal.rpow_add_of_nonneg (x := μ s) (1/2) (1/2)
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_assoc,← he]
      norm_num

/-- The first and second Gaussian transport scores require only the
first inverse reserve moment. The notation \(Q\) is the square of the
standardized reserve, \(R\) the inverse variance, and \(D\) the absolute
centred square, bounded by \(1+Q\). The mixed moment of \(QR\) is
supplied by the reserve law before the active window. -/
theorem terminalSmile_transport_scores_one_inverse_moment
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] {P Q R D S U : Ω → ℝ≥0∞}
    (hP : Measurable[m₀] P) (hQ : Measurable[m] Q)
    (hR : Measurable[m] R) (hD : Measurable[m] D)
    {C A : ℝ≥0∞}
    (hCond : ∀ s : Set Ω, MeasurableSet[m] s →
      (∫⁻ w in s, (P w)^2 ∂μ) ≤ C*μ s)
    (hRint : (∫⁻ w, R w ∂μ) ≤ A) (hQR : (∫⁻ w, Q w*R w ∂μ) ≤ A)
    (hD₀ : ∀ᵐ w ∂μ, D w ≤ 1+Q w)
    (hS : ∀ᵐ w ∂μ, S w ≤ 2*(P w)^2*(1+Q w*R w))
    (hU : ∀ᵐ w ∂μ, U w ≤ P w*(1+(Q w*R w)^(1/2:ℝ)+D w*R w)) :
    (∫⁻ w, S w ∂μ) ≤ 2*C*(1+A) ∧
      (∫⁻ w, U w ∂μ) ≤ C^(1/2:ℝ)*(1+A^(1/2:ℝ)+2*A) := by
  let X₁ := fun w => 1+Q w*R w
  let X₂ := fun w => 1+(Q w*R w)^(1/2:ℝ)+D w*R w
  have hX₁ : Measurable[m] X₁ := measurable_const.add (hQ.mul hR)
  have hX₂ : Measurable[m] X₂ :=
    (measurable_const.add ((hQ.mul hR).pow_const _)).add (hD.mul hR)
  have hQRm : Measurable[m₀] (fun w => Q w*R w) := (hQ.mul hR).mono hm le_rfl
  have hX₁int : (∫⁻ w, X₁ w ∂μ) ≤ 1+A := by
    rw [show X₁ = fun w => 1+Q w*R w from rfl,lintegral_add_left measurable_const,lintegral_const]
    simpa using add_le_add_left hQR (1:ℝ≥0∞)
  have hRoot : (∫⁻ w, (Q w*R w)^(1/2:ℝ) ∂μ) ≤ A^(1/2:ℝ) :=
    (lintegral_half_power_le μ hQRm).trans (by rw [measure_univ,ENNReal.one_rpow,mul_one]; gcongr)
  have hDR : (∫⁻ w, D w*R w ∂μ) ≤ 2*A := by
    have h := lintegral_mono_ae (hD₀.mono fun w hw => mul_le_mul_of_nonneg_right hw (zero_le : 0 ≤ R w))
    calc
      _ ≤ ∫⁻ w, (1+Q w)*R w ∂μ := h
      _ = (∫⁻ w, R w ∂μ) + ∫⁻ w, Q w*R w ∂μ := by
        simp_rw [add_mul,one_mul]
        exact lintegral_add_right _ hQRm
      _ ≤ _ := by rw [two_mul]; exact add_le_add hRint hQR
  have hX₂int : (∫⁻ w, X₂ w ∂μ) ≤ 1+A^(1/2:ℝ)+2*A := by
    dsimp only [X₂]
    have hMeas : Measurable[m₀] (fun w => 1+(Q w*R w)^(1/2:ℝ)) :=
      measurable_const.add (hQRm.pow_const _)
    rw [lintegral_add_left hMeas,lintegral_add_left measurable_const,
      lintegral_const,measure_univ,mul_one]
    exact add_le_add (add_le_add_right hRoot 1) hDR
  constructor
  · calc
      _ ≤ ∫⁻ w, 2*((P w)^2*X₁ w) ∂μ := lintegral_mono_ae
        (hS.mono fun w hw => by simpa only [X₁,mul_assoc] using hw)
      _ = 2*∫⁻ w, (P w)^2*X₁ w ∂μ := lintegral_const_mul' _ _ (by simp)
      _ ≤ 2*(C*(1+A)) := by
        gcongr
        exact (lintegral_mul_le_of_setLIntegral_le hm μ (hP.pow_const (2:ℕ)) hX₁ hCond).trans
          (mul_le_mul_of_nonneg_left hX₁int (zero_le : 0 ≤ C))
      _ = _ := by rw [mul_assoc]
  · exact (lintegral_mono_ae hU).trans
      ((lintegral_mul_le_of_setLIntegral_le hm μ hP hX₂
        (terminalSmile_preWindow_envelope_firstMoment μ hP hCond)).trans
          (mul_le_mul_of_nonneg_left hX₂int (zero_le : 0 ≤ C^(1/2:ℝ))))

/-- A standard Gaussian reserve independent of the inverse free-window
variance consumes exactly the first inverse moment in the mixed
quadratic score budget. -/
theorem terminalSmile_standardGaussian_sq_inverse_reserve
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Ω → ℝ} {R : Ω → ℝ≥0∞}
    (hG : HasLaw G (gaussianReal 0 1) μ) (hR : Measurable R) (hInd : IndepFun G R μ) :
    (∫⁻ w, ENNReal.ofReal ((G w)^2)*R w ∂μ) = ∫⁻ w, R w ∂μ := by
  have hG₂ : MemLp G 2 μ :=
    ((hG.map_eq.symm ▸ memLp_id_gaussianReal (μ := 0) (v := 1) 2)).comp_of_map hG.aemeasurable
  have hMean : (∫ w,G w ∂μ) = 0 := hG.integral_eq.trans integral_id_gaussianReal
  have hVar : (∫ w,(G w)^2 ∂μ) = 1 := by
    have h := hG.variance_eq
    rw [variance_eq_integral hG.aemeasurable,hMean,variance_id_gaussianReal] at h
    simpa only [sub_zero,NNReal.coe_one] using h
  have hSq : (∫⁻ w, ENNReal.ofReal ((G w)^2) ∂μ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG₂.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      hVar,ENNReal.ofReal_one]
  let Q := fun r : ℝ => ENNReal.ofReal (r^2)
  have hQ : Measurable Q := (measurable_id.pow_const _).ennreal_ofReal
  have hI := hInd.comp hQ measurable_id
  have hMul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
    (hQ.comp_aemeasurable hG.aemeasurable) hR.aemeasurable hI
  change (∫⁻ w, ((Q ∘ G) * R) w ∂μ) = _
  rw [hMul]
  change (∫⁻ w, ENNReal.ofReal ((G w)^2) ∂μ) * ∫⁻ w, R w ∂μ = _
  rw [hSq,one_mul]

end DufetelleMath.MathematicalFinance
