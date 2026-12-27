/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightTerminal
import DufetelleMath.MathematicalFinance.CIRSignedPivotIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exponential left-tail estimates for signed terminal integration in the light pivot. -/

open Filter MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate T a b : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "law[" p "]" => cirPriceGammaLaw ν rate p
local notation "tail[" u "]" => Set.indicator (Iic u) (fun _ : ℝ => (1 : ℝ))

include hν hr in
/-- The factor distribution contributes unit mass. On the central band the price
weight is at most `exp x`, so no moment estimate on the moving law is needed. -/
theorem cirLightEnergyMeasure_leftTail (u : ℝ) :
    (μ).real (Prod.fst ⁻¹' Iic u) ≤ Real.exp u := by
  let m := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0)
  let _ : IsFiniteMeasure m := cirPriceBandMeasure_finite 0
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have hp : MeasurePreserving Prod.fst μ m := by
    rw [cirLightEnergyMeasure_eq_prod]
    exact measurePreserving_fst
  rw [hp.measureReal_preimage measurableSet_Iic.nullMeasurableSet, measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
  rw [← integral_exp_Iic u,ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic u)
    (ae_of_all _ fun x => (Real.exp_pos x).le)]
  unfold m
  rw [withDensity_apply _ measurableSet_Iic]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  rw [cirPriceBandWeight,sub_zero,Real.exp_le_exp,neg_le]
  exact (neg_le_abs x).trans ((Real.sqrt_sq_eq_abs x).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)))

include hν hr in
/-- Cauchy–Schwarz with the truncated density ratio gives the rate `1/2` and
the same multiplicative constant as in the uniform ratio estimate. -/
theorem cirResetTerminalTail_bound {p : ℝ → ℝ} (hp : IsCIRProbabilityReference ν rate p)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ x, ‖p x / cirPriceBandWeight 0 x‖ ≤ K)
    (L : H →L[ℝ] ℝ) (hL : ∀ v : H, L v = ∫ z, v z ∂law[p])
    (u : ℝ) (v w : H) (hw : ∀ᵐ z ∂μ, w z = tail[u] z.1 * v z) :
    ‖L w‖ ≤ (K * Real.exp ((1/2)*u)) * ‖v‖ := by
  let _ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic u
  have hS : MeasurableSet S := measurable_fst measurableSet_Iic
  let e : H := indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ)
  have he : ∀ᵐ z ∂μ, e z = tail[u] z.1 := by
    have hh : e =ᵐ[μ] S.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    filter_upwards [hh] with z hz
    rw [hz]
    by_cases hz' : z.1 ∈ Iic u
    · rw [indicator_of_mem (show z ∈ S from hz'),indicator_of_mem hz']
    · rw [indicator_of_notMem (show z ∉ S from hz'),indicator_of_notMem hz']
  have hn : ‖e‖ ≤ Real.exp ((1/2)*u) := by
    unfold e
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, one_div, inv_mul_eq_div, Real.exp_half]
    exact Real.sqrt_le_sqrt (cirLightEnergyMeasure_leftTail hν hr u)
  let f (z : ℝ × ℝ) := p z.1 / cirPriceBandWeight 0 z.1
  have hf : Measurable f := (hp.1.comp measurable_fst).div
    ((continuous_cirPriceBandWeight 0).measurable.comp measurable_fst)
  have hfK : ∀ᵐ z ∂μ, ‖f z‖ ≤ K := ae_of_all _ fun z => hb z.1
  let A : H →L[ℝ] H := boundedRealLpMultiplier hf.aestronglyMeasurable hfK
  have hA : ‖A‖ ≤ K := norm_boundedRealLpMultiplier_le hf.aestronglyMeasurable hK hfK
  have hAe : ∀ᵐ z ∂μ, A e z = f z * tail[u] z.1 := by
    filter_upwards [boundedRealLpMultiplier_ae hf.aestronglyMeasurable hfK e,he] with z hz h
    exact hz.trans (congrArg (f z * ·) h)
  have hac : law[p] ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 p hp.1]
    exact withDensity_absolutelyContinuous _ _
  have heq : L w = ⟪v,A e⟫_ℝ := by
    rw [hL,inner_cirPriceGammaLaw_pivot hν hr 0 hp (fun _ => rfl) v (A e)
      (fun z => tail[u] z.1) hAe]
    apply integral_congr_ae
    exact hac.ae_le (hw.mono fun z hz => hz.trans (mul_comm _ _))
  rw [heq,real_inner_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((A.le_of_opNorm_le hA e).trans (mul_le_mul_of_nonneg_left hn hK)) (norm_nonneg v))

include hν hr in
/-- The constants work simultaneously for all terminal dates, all representatives
of the terminal functional, and all signed inputs in the pivot. -/
theorem IsCIRRegularReference.resetTerminalTail {Q : ℝ → ℝ → ℝ}
    (hq : IsCIRRegularReference ν rate T Q) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (t : Θ) (L : H →L[ℝ] ℝ),
      (∀ v : H, Integrable (fun z => v z) law[Q t.val] ∧ L v = ∫ z, v z ∂law[Q t.val]) →
      ∀ (u : ℝ) (v w : H), (∀ᵐ z ∂μ, w z = tail[u] z.1 * v z) →
        ‖L w‖ ≤ (K * Real.exp (c*u)) * ‖v‖ := by
  obtain ⟨K,hK,hb⟩ := hq.2.2.2
  exact ⟨1/2,K,by norm_num,hK,fun t L hL =>
    cirResetTerminalTail_bound hν hr (hq.1 t) hK (hb t) L (fun v => (hL v).2)⟩

include hν hr in
theorem cirPointwiseStationary_resetTerminalTail (hb : 1 ≤ b) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ L : H →L[ℝ] ℝ,
      (∀ v : H, Integrable (fun z => v z) law[cirStationaryPriceDensity b] ∧
        L v = ∫ z, v z ∂law[cirStationaryPriceDensity b]) →
      ∀ (u : ℝ) (v w : H), (∀ᵐ z ∂μ, w z = tail[u] z.1 * v z) →
        ‖L w‖ ≤ (K * Real.exp (c*u)) * ‖v‖ := by
  obtain ⟨c,K,hc,hK,h⟩ := IsCIRRegularReference.resetTerminalTail hν hr
    (isCIRRegularReference_stationary hν hr 0 hb)
  exact ⟨c,K,hc,hK,h ⟨0,le_rfl,le_rfl⟩⟩

include hν hr in
theorem cirCompensatedGaussian_resetTerminalTail (T : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (t : Icc (0 : ℝ) T) (L : H →L[ℝ] ℝ),
      (∀ v : H, Integrable (fun z => v z) law[cirGaussianCompensatedPriceDensityAt a b t.val] ∧
        L v = ∫ z, v z ∂law[cirGaussianCompensatedPriceDensityAt a b t.val]) →
      ∀ (u : ℝ) (v w : H), (∀ᵐ z ∂μ, w z = tail[u] z.1 * v z) →
        ‖L w‖ ≤ (K * Real.exp (c*u)) * ‖v‖ :=
  IsCIRRegularReference.resetTerminalTail hν hr (isCIRRegularReference_gaussian hν hr T ha hb)

end DufetelleMath.MathematicalFinance
