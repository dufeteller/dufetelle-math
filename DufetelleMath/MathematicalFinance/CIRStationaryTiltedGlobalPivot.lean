import DufetelleMath.MathematicalFinance.CIRGlobalPricePivot
import DufetelleMath.MathematicalFinance.CIRStationaryInitialTraceLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Passing uniform price-band states to an exponentially tilted stationary pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

/-- The stationary price density after a left exponential tilt. -/
noncomputable def cirStationaryTiltedPriceDensity (b a x : ℝ) : ℝ :=
  cirStationaryPriceDensity b x * Real.exp (-(2*a)*x)

private theorem continuous_cirStationaryTiltedPriceDensity (b a : ℝ) : Continuous (cirStationaryTiltedPriceDensity b a) := by
  unfold cirStationaryTiltedPriceDensity cirStationaryPriceDensity cirStationaryRawPriceDensity
  fun_prop

private theorem cirStationaryTiltedPriceDensity_pos {b : ℝ} (hb : 1 ≤ b) (a x : ℝ) :
    0 < cirStationaryTiltedPriceDensity b a x := mul_pos ((cirStationaryPriceDensity_positive_and_mass hb).1 x) (Real.exp_pos _)

private theorem integrable_cirStationaryTiltedPriceDensity {b a : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) (hab : 2*a < b) :
    Integrable (cirStationaryTiltedPriceDensity b a) := by
  let C := (∫ x, cirStationaryRawPriceDensity b x)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (integral_nonneg (fun _ => (Real.exp_pos _).le))
  have h := continuous_cirStationaryTiltedPriceDensity b a
  have hLeft : IntegrableOn (cirStationaryTiltedPriceDensity b a) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (sub_pos.mpr hab) 0).const_mul C).mono' h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Iic (0 : ℝ)) measurableSet_Iic] with x hx
    have hs : -x ≤ Real.sqrt (1+x^2) := (neg_le_abs x).trans
      ((Real.sqrt_sq_eq_abs x).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)))
    rw [Real.norm_of_nonneg (cirStationaryTiltedPriceDensity_pos hb a x).le]
    change (C*Real.exp (-b*Real.sqrt (1+x^2)))*Real.exp (-(2*a)*x) ≤ C*Real.exp ((b-2*a)*x)
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
    nlinarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hb)]
  have hRight : IntegrableOn (cirStationaryTiltedPriceDensity b a) (Ioi 0) := by
    apply (cirStationaryPriceDensity_positive_and_mass hb).2.1.integrableOn.mono' h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (cirStationaryTiltedPriceDensity_pos hb a x).le,cirStationaryTiltedPriceDensity]
    exact mul_le_of_le_one_right ((cirStationaryPriceDensity_positive_and_mass hb).1 x).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le))
  exact integrableOn_univ.mp (by simpa only [Iic_union_Ioi] using hLeft.union hRight)

private theorem lipschitzWith_log_cirStationaryTiltedPriceDensity {b a : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) :
    LipschitzWith ⟨b+2*a,by linarith⟩ (Real.log ∘ cirStationaryTiltedPriceDensity b a) := by
  let C := (∫ x, cirStationaryRawPriceDensity b x)⁻¹
  have hC : C ≠ 0 := by
    intro h
    have hz : cirStationaryPriceDensity b 0 = 0 := by
      change C*cirStationaryRawPriceDensity b 0 = 0
      rw [h,zero_mul]
    exact ((cirStationaryPriceDensity_positive_and_mass hb).1 0).ne' hz
  have he : Real.log ∘ cirStationaryTiltedPriceDensity b a =
      fun x => Real.log C + b*Real.log (cirPriceBandWeight 0 x) + (-(2*a))*x := by
    funext x
    change Real.log ((C*Real.exp (-b*Real.sqrt (1+x^2)))*Real.exp (-(2*a)*x)) = _
    rw [Real.log_mul (mul_ne_zero hC (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
      Real.log_mul hC (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
    simp only [cirPriceBandWeight,sub_zero,Real.log_exp]
    ring
  rw [he]
  have hD (x : ℝ) : HasDerivAt (fun y => Real.log C + b*Real.log (cirPriceBandWeight 0 y) + (-(2*a))*y)
      (b*(-(x-0)/Real.sqrt (1+(x-0)^2))-(2*a)) x := by
    simpa only [sub_eq_add_neg,Pi.add_apply,id_eq,one_mul,mul_one] using
      (((cirPriceBandWeight_logDeriv 0 x).1.const_mul b).const_add (Real.log C)).fun_add
        ((hasDerivAt_id x).const_mul (-(2*a)))
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hD x).differentiableAt) fun x => ?_
  rw [(hD x).deriv]
  change ‖b*(-(x-0)/Real.sqrt (1+(x-0)^2))-(2*a)‖ ≤ b+2*a
  have hs : |-(x-0)/Real.sqrt (1+(x-0)^2)| ≤ 1 := by
    rw [neg_div,abs_neg]
    exact (cirPriceBandWeight_logDeriv 0 x).2
  rw [Real.norm_eq_abs]
  rw [sub_eq_add_neg]
  exact (abs_add_le ..).trans (by
    rw [abs_neg]
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hb),abs_of_nonneg (by positivity : 0 ≤ 2*a)]
    exact add_le_add ((mul_le_mul_of_nonneg_left hs (zero_le_one.trans hb)).trans_eq (mul_one b)) le_rfl)

/-- Uniform local pivot energy supplies an exponential moment on the stationary global pivot. -/
theorem exists_memLp_cirStationaryInitialTraceLaw_tilt_of_band_bound {b a ν rate : ℝ}
    (hb : 1 ≤ b) (ha : 0 ≤ a) (hab : 2*a < b) (hν : 0 < ν) (hr : 0 < rate)
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) {B : ℝ≥0∞} (hB₀ : B ≠ ∞)
    (hB : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), ∫⁻ y,
      ENNReal.ofReal ((u (x,y))^2) ∂gammaMeasure ν rate) ≤ B) :
    ∃ hState : MemLp (fun z : ℝ × ℝ => Real.exp (-a*z.1)*u z) 2 (cirStationaryInitialTraceLaw b ν rate),
      ‖hState.toLp _‖^2 ≤ Real.exp (b+2*a)*B.toReal*(∫ x, cirStationaryTiltedPriceDensity b a x) := by
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let q := cirStationaryPriceDensity b
  let q' := cirStationaryTiltedPriceDensity b a
  let W := (volume.withDensity (ENNReal.ofReal ∘ q')).prod γ
  let μ := cirStationaryInitialTraceLaw b ν rate
  let w (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-(2*a)*z.1))
  have hq : Measurable q := by unfold q cirStationaryPriceDensity cirStationaryRawPriceDensity; fun_prop
  have hq' := (continuous_cirStationaryTiltedPriceDensity b a).measurable
  have hw : Measurable w := by unfold w; fun_prop
  have hQ : (∫⁻ x, ENNReal.ofReal (q' x)) ≠ ∞ := by
    have hf := (integrable_cirStationaryTiltedPriceDensity hb ha hab).hasFiniteIntegral
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (cirStationaryTiltedPriceDensity_pos hb a x).le)).mp hf).ne
  have hLp : MemLp u 2 W := memLp_cirPhysicalPricePivot_of_band_bound q' hq'
    (cirStationaryTiltedPriceDensity_pos hb a) (lipschitzWith_log_cirStationaryTiltedPriceDensity hb ha) hQ γ u hu hB₀ hB
  have hW : W = μ.withDensity w := by
    change (volume.withDensity (ENNReal.ofReal ∘ q')).prod γ =
      ((volume.withDensity (ENNReal.ofReal ∘ q)).prod γ).withDensity w
    have hF : Measurable (ENNReal.ofReal ∘ q') := hq'.ennreal_ofReal
    have hG : Measurable (ENNReal.ofReal ∘ q) := hq.ennreal_ofReal
    rw [prod_withDensity_left (μ := volume) (ν := γ) hF,prod_withDensity_left (μ := volume) (ν := γ) hG]
    have hMul := withDensity_mul (volume.prod γ) (f := fun z : ℝ × ℝ => (ENNReal.ofReal ∘ q) z.1)
      (hG.comp measurable_fst) hw
    rw [← hMul]
    congr 1
    funext z
    exact ENNReal.ofReal_mul ((cirStationaryPriceDensity_positive_and_mass hb).1 z.1).le
  have hSquared := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hLp
  rw [hW] at hSquared
  have hi := (integrable_withDensity_iff hw (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)).mp hSquared
  let v (z : ℝ × ℝ) := Real.exp (-a*z.1)*u z
  have hv : Measurable v := (measurable_fst.const_mul (-a)).exp.mul hu
  have he (z : ℝ × ℝ) : v z^2 = u z^2*(w z).toReal := by
    change (Real.exp (-a*z.1)*u z)^2 = u z^2*(w z).toReal
    rw [show (w z).toReal = Real.exp (-(2*a)*z.1) from ENNReal.toReal_ofReal (Real.exp_pos _).le,
      mul_pow,← Real.exp_nat_mul]
    rw [show (↑(2 : ℕ) : ℝ)*(-a*z.1) = -(2*a)*z.1 by push_cast; ring,mul_comm]
  have hSq : Integrable (fun z => v z^2) μ := hi.congr (ae_of_all _ fun z => (he z).symm)
  have hState := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hSq
  refine ⟨hState,?_⟩
  have hNorm : ‖hState.toLp v‖^2 = ∫ z, v z^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hState.coeFn_toLp] with z hz
    rw [hz,Real.inner_apply,pow_two]
  have hF : Measurable (fun z => ENNReal.ofReal (u z^2)) := (hu.pow_const 2).ennreal_ofReal
  have hIntegral : (∫⁻ z, ENNReal.ofReal (v z^2) ∂μ) = ∫⁻ z, ENNReal.ofReal (u z^2) ∂W := by
    rw [hW,lintegral_withDensity_eq_lintegral_mul μ hw hF]
    apply lintegral_congr
    intro z
    rw [he,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal]
    · exact mul_comm _ _
    · exact ENNReal.ofReal_ne_top
  let L : ℝ≥0 := ⟨b+2*a,by linarith⟩
  have hSum := cirPhysicalPricePivot_lintegral_le_of_band_bound q' hq'
    (cirStationaryTiltedPriceDensity_pos hb a) (lipschitzWith_log_cirStationaryTiltedPriceDensity hb ha)
    hQ γ (fun z => ENNReal.ofReal (u z^2)) hF hB
  change (∫⁻ z, ENNReal.ofReal (u z^2) ∂W) ≤
    ENNReal.ofReal (Real.exp L) * B * (∫⁻ x, ENNReal.ofReal (q' x)) at hSum
  rw [← hIntegral,← ofReal_integral_eq_lintegral_ofReal hSq (ae_of_all _ fun z => sq_nonneg (v z)),← hNorm,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cirStationaryTiltedPriceDensity hb ha hab)
      (ae_of_all _ fun x => (cirStationaryTiltedPriceDensity_pos hb a x).le)] at hSum
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₀)
    ENNReal.ofReal_ne_top) hSum
  change ‖hState.toLp v‖^2 ≤ Real.exp (b+2*a)*B.toReal*(∫ x, q' x)
  have hL : (L : ℝ) = b+2*a := rfl
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal
      (integral_nonneg (fun x => (cirStationaryTiltedPriceDensity_pos hb a x).le)),hL,q'] using hReal

end DufetelleMath.MathematicalFinance
