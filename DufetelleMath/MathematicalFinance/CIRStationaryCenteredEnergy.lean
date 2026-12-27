/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.CenteredDensityEnergy
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Foundations.Analysis.SingularBoundaryTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Foundations.Probability.GammaHardy
import LSV.CenteredRawFisherCoercivity

/-! The centered price dissipation at the stationary CIR factor. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Probability

/-- The centered CIR price direction controls the raw weighted energy
with the coefficient ((ν-1)/ν), determined by the exact inverse
moment of the stationary gamma factor. -/
theorem cirStationary_centered_price_energy {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (f : ℝ → ℝ) (hf : MemLp f 2 (gammaMeasure ν rate))
    (hF : (∫ y, f y ∂gammaMeasure ν rate) = 0) :
    let μ := gammaMeasure ν rate
    let m := fun y => rate*y/ν
    let k := ∫ y, m y*f y ∂μ
    Integrable (fun y => m y*(f y-k)^2) μ →
    Integrable (fun y => m y*(f y)^2) μ ∧
      ((ν-1)/ν)*(∫ y, m y*(f y)^2 ∂μ) ≤ ∫ y, m y*(f y-k)^2 ∂μ := by
  intro μ m k hE
  have hν₀ : 0 < ν := by linarith
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  have hmPos : ∀ᵐ y ∂μ, 0 < m y := by
    apply Filter.Eventually.mono (p := fun y : ℝ => 0 < y) _
      (fun y hy => div_pos (mul_pos hr hy) hν₀)
    rw [ae_iff]
    simp only [not_lt]
    change (gammaMeasure ν rate) (Iic 0) = 0
    rw [gammaMeasure,withDensity_apply _ measurableSet_Iic]
    calc
      _ = ∫⁻ _ : ℝ in Iic 0, (0:ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Iic (fun y hy => by
          rcases lt_or_eq_of_le (show y ≤ 0 from hy) with hn | he
          · exact gammaPDF_of_neg hn
          · subst y
            rw [gammaPDF_of_nonneg le_rfl,Real.zero_rpow (show ν-1 ≠ 0 by linarith),mul_zero,
              zero_mul,ENNReal.ofReal_zero])
      _ = _ := by simp
  have hM : MemLp m 2 μ := by
    have i₂ : Integrable (fun y : ℝ => y^2) μ := by
      simpa only [Real.rpow_two] using
        (integrable_gammaMeasure_rpow (a := ν) (r := rate) (t := 2) hν₀ hr (by positivity))
    have hi : MemLp id 2 μ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr i₂
    have he : m = fun y => (rate/ν)*y := funext (fun y => by dsimp only [m]; ring)
    rw [he]
    exact hi.const_mul _
  have hInv : Integrable (fun y => (m y)⁻¹) μ := by
    have h := integrable_gammaMeasure_rpow (a := ν) (r := rate) (t := -1) hν₀ hr (by linarith)
    rw [show (fun y => (m y)⁻¹) = fun y => (ν/rate)*y⁻¹ from by
      funext y
      dsimp only [m]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring]
    exact (by simpa only [Real.rpow_neg_one] using h.const_mul (ν/rate))
  obtain ⟨hMean,_,hI⟩ := gammaMeasure_normalizedFactor_moments hν hr
  have h := LSV.centered_raw_fisher_bound m f hmPos (hM.integrable (by norm_num)) hInv
    (hf.integrable (by norm_num)) (hM.integrable_mul hf) hMean hF hE
  refine ⟨h.1,?_⟩
  have hB := h.2
  change _ ≤ (∫ y, (m y)⁻¹ ∂gammaMeasure ν rate)*_ at hB
  rw [hI] at hB
  let X := ∫ y, m y*(f y)^2 ∂μ
  let Y := ∫ y, m y*(f y-k)^2 ∂μ
  change X ≤ (ν/(ν-1))*Y at hB
  change ((ν-1)/ν)*X ≤ Y
  apply le_of_mul_le_mul_left ?_ (show 0 < ν from hν₀)
  have hp : 0 < ν-1 := by linarith
  have h := mul_le_mul_of_nonneg_left hB hp.le
  calc
    _ = (ν-1)*X := by field_simp
    _ ≤ (ν-1)*(ν/(ν-1)*Y) := h
    _ = _ := by field_simp [hp.ne']

/-- The positive gamma density is integrable as a Lebesgue density. -/
private theorem integrable_gammaPDFReal {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) :
    Integrable (gammaPDFReal ν rate) volume := by
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  have h : Integrable (fun _ : ℝ => (1 : ℝ)) (gammaMeasure ν rate) := integrable_const _
  change Integrable _ (volume.withDensity (fun y => ENNReal.ofReal (gammaPDFReal ν rate y))) at h
  simpa only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hr _), smul_eq_mul, mul_one] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gammaPDFReal ν rate).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp h

/-- The two local gamma energy terms control the derivative of the
diffusion flux, and weighted mass integrability forces its zero trace. -/
theorem tendsto_zero_cir_diffusion_flux_of_energy
    {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hT : 0 < T)
    {f fy : ℝ → ℝ} (hf : Measurable f) (hfy : Measurable fy)
    (hDerivative : ∀ y ∈ Ioc 0 T, HasDerivAt f (fy y) y)
    (hEnergy : IntegrableOn (fun y => gammaPDFReal ν rate y * (f y)^2) (Ioo 0 T))
    (hGrad : IntegrableOn (fun y => gammaPDFReal ν rate y * (y * (fy y)^2)) (Ioo 0 T)) :
    Tendsto (fun y => y * gammaPDFReal ν rate y * f y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let π := gammaPDFReal ν rate
  have hπ : Measurable π := measurable_gammaPDFReal ν rate
  have hπ₀ (y : ℝ) : 0 ≤ π y := gammaPDFReal_nonneg hν hr y
  have hp : IntegrableOn π (Ioo 0 T) := (integrable_gammaPDFReal hν hr).integrableOn
  have hlinear (z : ℝ) : ‖z‖ ≤ 1 + z^2 := by
    rw [Real.norm_eq_abs]
    have hb := sq_nonneg (|z| - 1 / 2)
    rw [sub_sq, sq_abs] at hb
    linarith
  have hfInt : IntegrableOn (fun y => π y * f y) (Ioo 0 T) := by
    refine (hp.add hEnergy).mono' (hπ.mul hf).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun y => by
      rw [norm_mul, Real.norm_eq_abs (π y), abs_of_nonneg (hπ₀ y)]
      change π y * ‖f y‖ ≤ π y + π y * (f y)^2
      rw [← mul_one_add]
      exact mul_le_mul_of_nonneg_left (hlinear _) (hπ₀ _))
  have hpf : IntegrableOn (fun y => (ν - rate*y) * (π y * f y)) (Ioo 0 T) := by
    refine (hfInt.norm.const_mul (|ν| + |rate| * T)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul, Real.norm_eq_abs (ν - rate*y)]
    change |ν - rate*y| * ‖π y * f y‖ ≤ (|ν| + |rate| * T) * ‖π y * f y‖
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have habs : |ν - rate*y| ≤ |ν| + |rate*y| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le ν (rate*y)
    rw [abs_mul, abs_of_pos hy.1] at habs
    exact habs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg _)))
  have hpy : IntegrableOn (fun y => π y * y) (Ioo 0 T) := by
    refine (hp.const_mul T).mono' (hπ.mul measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hπ₀ y), abs_of_pos hy.1]
    exact (mul_le_mul_of_nonneg_left hy.2.le (hπ₀ y)).trans_eq (mul_comm _ _)
  have hyInt : IntegrableOn (fun y => y * π y * fy y) (Ioo 0 T) := by
    refine (hpy.add hGrad).mono' ((measurable_id.mul hπ).mul hfy).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul, Real.norm_eq_abs (y * π y), abs_of_nonneg (mul_nonneg hy.1.le (hπ₀ y))]
    have h := mul_le_mul_of_nonneg_left (hlinear (fy y)) (mul_nonneg hy.1.le (hπ₀ y))
    convert h using 1
    simp only [Pi.add_apply]
    change π y * y + π y * (y * fy y ^ 2) = _
    ring
  let flux y := y * π y * f y
  let gradient y := (ν - rate*y) * (π y * f y) + y * π y * fy y
  have hI : IntervalIntegrable gradient volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hpf.add hyInt)
  have hd (y : ℝ) (hy : y ∈ Ioc 0 T) : HasDerivAt flux (gradient y) y := by
    have h := (DufetelleMath.Probability.hasDerivAt_mul_gammaPDFReal_interior ν rate y hy.1).fun_mul
      (hDerivative y hy)
    exact h.congr_deriv (by dsimp [gradient, π]; ring)
  have hbalance (x : ℝ) (hx : x ∈ Ioc 0 T) : flux x = flux T - ∫ y in x..T, gradient y := by
    have hint : IntervalIntegrable gradient volume x T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2).2
        ((hpf.add hyInt).mono_set (Ioo_subset_Ioo_left hx.1.le))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (fun y hy => (hd y ⟨hx.1.trans_le hy.1, hy.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hd y ⟨hx.1.trans hy.1, hy.2.le⟩) hint
    rw [h, sub_sub_cancel]
  have hquot : IntegrableOn (fun y => flux y / y) (Ioo 0 T) := by
    refine hfInt.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    dsimp [flux]
    field_simp [hy.1.ne']
  exact Analysis.tendsto_zero_of_integrable_flux_div hT hI hbalance hquot

/-- Horizontal current after removing the scalar marginal, with the
stationary gamma covariance drift and the two first-moment corrections. -/
noncomputable def cirCenteredHorizontalFlux (ν rate a c D k kx : ℝ) (u uy ux : ℝ → ℝ) (y : ℝ) : ℝ :=
  let m := rate * y / ν
  let b := c * (ν - rate * y)
  a * m * (ux y - kx) / 2 + c * y * uy y +
    (D * m + b) * u y - (D * m + b / 2) * k

/-- The centered horizontal flux has exactly zero gamma mean. The
covariance current cancels by integration by parts and both price terms
use the normalized first moment of the factor. -/
theorem integral_cirCenteredHorizontalFlux_eq_zero
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (a c D : ℝ)
    (u ux : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hS : HasCompactSupport u) (hPos : tsupport u ⊆ Ioi 0)
    (hux : Integrable (fun y => (rate * y / ν) * ux y) (gammaMeasure ν rate)) :
    let k := ∫ y, (rate * y / ν) * u y ∂gammaMeasure ν rate
    let kx := ∫ y, (rate * y / ν) * ux y ∂gammaMeasure ν rate
    (∫ y, cirCenteredHorizontalFlux ν rate a c D k kx u (deriv u) ux y ∂gammaMeasure ν rate) = 0 := by
  intro k kx
  let μ := gammaMeasure ν rate
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let m (y : ℝ) := rate * y / ν
  let v (y : ℝ) := ν - rate * y
  let Y (y : ℝ) := y * deriv u y
  have hm : (∫ y, m y ∂μ) = 1 := (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1
  have im : Integrable m μ := by
    by_contra hn
    have hm' : (∫ y, m y ∂μ) = 1 := hm
    rw [integral_undef hn] at hm'
    norm_num at hm'
  have hmC : Continuous m := by unfold m; fun_prop
  have hvC : Continuous v := by unfold v; fun_prop
  have huM : Integrable (fun y => m y * u y) μ :=
    (hmC.mul hu.continuous).integrable_of_hasCompactSupport hS.mul_left
  have huV : Integrable (fun y => v y * u y) μ :=
    (hvC.mul hu.continuous).integrable_of_hasCompactSupport hS.mul_left
  have hY : Integrable Y μ :=
    (continuous_id.mul ((contDiff_infty_iff_deriv.mp hu).2.continuous)).integrable_of_hasCompactSupport
      hS.deriv.mul_left
  have hv : v = fun y => ν * (1 - m y) := by
    funext y
    dsimp [v, m]
    field_simp [hν₀.ne']
  have iV : Integrable v μ := by
    rw [hv]
    exact ((integrable_const _).sub im).const_mul ν
  have meanV : ∫ y, v y ∂μ = 0 := by
    rw [hv, integral_const_mul, integral_sub (integrable_const _) im, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hm, sub_self, mul_zero]
  have changeMeasure (g : ℝ → ℝ) :
      (∫ y, g y ∂μ) = ∫ y, gammaPDFReal ν rate y * g y := by
    change (∫ y, g y ∂volume.withDensity (fun y => ENNReal.ofReal (gammaPDFReal ν rate y))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal ν rate).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g]
    simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν₀ hr _), smul_eq_mul]
  have current : (∫ y, Y y ∂μ) + (∫ y, v y * u y ∂μ) = 0 := by
    rw [changeMeasure Y, changeMeasure (fun y => v y * u y)]
    have hYπ : (fun y => gammaPDFReal ν rate y * Y y) = fun y => y * gammaPDFReal ν rate y * deriv u y := by
      funext y; dsimp [Y]; ring
    have hvπ : (fun y => gammaPDFReal ν rate y * (v y * u y)) =
        fun y => -((rate*y - ν) * gammaPDFReal ν rate y * u y) := by
      funext y; dsimp [v]; ring
    rw [hYπ, hvπ, DufetelleMath.Probability.integral_gammaPDFReal_centered_current_cancel u hu hS hPos,
      integral_neg, add_neg_cancel]
  let A y := (a/2) * (m y * ux y - kx * m y)
  let C y := c * (Y y + v y * u y)
  let E y := D * (m y * u y - k * m y)
  let J y := (c * k / 2) * v y
  have iA : Integrable A μ := (hux.sub (im.const_mul kx)).const_mul (a/2)
  have iC : Integrable C μ := (hY.add huV).const_mul c
  have iE : Integrable E μ := (huM.sub (im.const_mul k)).const_mul D
  have iJ : Integrable J μ := iV.const_mul (c*k/2)
  have hflux : cirCenteredHorizontalFlux ν rate a c D k kx u (deriv u) ux =
      fun y => A y + C y + E y - J y := by
    funext y
    dsimp [cirCenteredHorizontalFlux, A, C, E, J, m, v, Y]
    ring
  change (∫ y, cirCenteredHorizontalFlux ν rate a c D k kx u (deriv u) ux y ∂μ) = _
  have hSplit : (∫ y, A y + C y + E y - J y ∂μ) =
      ((∫ y, A y ∂μ) + (∫ y, C y ∂μ) + (∫ y, E y ∂μ)) - ∫ y, J y ∂μ := by
    have h₁ := integral_sub ((iA.add iC).add iE) iJ
    have h₂ := integral_add (iA.add iC) iE
    have h₃ := integral_add iA iC
    simp only [Pi.add_apply] at h₁ h₂
    rw [h₁, h₂, h₃]
  rw [hflux]
  change (∫ y, A y + C y + E y - J y ∂μ) = _
  rw [hSplit]
  have zA : ∫ y, A y ∂μ = 0 := by
    change (∫ y, (a/2) * (m y * ux y - kx * m y) ∂μ) = _
    rw [integral_const_mul, integral_sub hux (im.const_mul kx), integral_const_mul, hm, mul_one]
    change (a/2) * (kx-kx) = 0
    rw [sub_self, mul_zero]
  have zC : ∫ y, C y ∂μ = 0 := by
    change (∫ y, c * (Y y + v y * u y) ∂μ) = _
    rw [integral_const_mul, integral_add hY huV, current, mul_zero]
  have zE : ∫ y, E y ∂μ = 0 := by
    change (∫ y, D * (m y * u y - k * m y) ∂μ) = _
    rw [integral_const_mul, integral_sub huM (im.const_mul k), integral_const_mul,
      hm, mul_one]
    change D * (k - k) = 0
    rw [sub_self, mul_zero]
  have zJ : ∫ y, J y ∂μ = 0 := by
    change (∫ y, (c*k/2) * v y ∂μ) = _
    rw [integral_const_mul, meanV, mul_zero]
  rw [zA, zC, zE, zJ]
  norm_num

/-- Both weighted moments of the rank-one kernel are finite when the
reference gamma shape exceeds one. -/
theorem integral_gammaMeasure_rankOneKernel_moments {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    let m (y : ℝ) := rate * y / ν
    let kernel (y : ℝ) := (1 + m y)^2 / m y
    Integrable kernel (gammaMeasure ν rate) ∧
      (∫ y, kernel y ∂gammaMeasure ν rate) = ν / (ν - 1) + 3 ∧
      Integrable (fun y => (1+y) * kernel y) (gammaMeasure ν rate) ∧
      (∫ y, (1+y) * kernel y ∂gammaMeasure ν rate) =
        ν / (ν - 1) + 3 + (ν/rate) * (4 + 1/ν) := by
  intro m kernel
  let μ := gammaMeasure ν rate
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let : NullSingletonClass μ := by unfold μ gammaMeasure; infer_instance
  have hypos : ∀ᵐ y ∂μ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, μ.ae_ne (0 : ℝ)] with y hy h0
    exact lt_of_le_of_ne hy h0.symm
  have hmpos : ∀ᵐ y ∂μ, 0 < m y :=
    hypos.mono (fun y hy => div_pos (mul_pos hr hy) hν₀)
  obtain ⟨hm, hm₂, hInv⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  change (∫ y, m y ∂μ) = 1 at hm
  change (∫ y, (m y)^2 ∂μ) = 1+1/ν at hm₂
  change (∫ y, (m y)⁻¹ ∂μ) = ν/(ν-1) at hInv
  have im : Integrable m μ := by
    by_contra hi
    rw [integral_undef hi] at hm
    norm_num at hm
  have im₂ : Integrable (fun y => (m y)^2) μ := by
    by_contra hi
    rw [integral_undef hi] at hm₂
    have hpos : 0 < (1+1/ν : ℝ) := by positivity
    exact hpos.ne' hm₂.symm
  have ii : Integrable (fun y => (m y)⁻¹) μ := by
    by_contra hi
    rw [integral_undef hi] at hInv
    exact (div_pos hν₀ (sub_pos.mpr hν)).ne' hInv.symm
  let K (y : ℝ) := (m y)⁻¹ + 2 + m y
  let W (y : ℝ) := 1 + 2*m y + (m y)^2
  have hK : kernel =ᵐ[μ] K := by
    filter_upwards [hmpos] with y hy
    dsimp only [kernel, K]
    field_simp [hy.ne']
    ring
  have hW : (fun y => (1+y)*kernel y) =ᵐ[μ] fun y => K y + (ν/rate) * W y := by
    filter_upwards [hK, hmpos] with y hk hmy
    have hy : y = (ν/rate) * m y := by dsimp only [m]; field_simp [hν₀.ne', hr.ne']
    calc
      (1+y) * kernel y = (1 + (ν/rate) * m y) * K y := by
        rw [hk]
        congr 1
        exact congrArg (fun z : ℝ => 1+z) hy
      _ = K y + (ν/rate) * W y := by
        dsimp only [K, W]
        field_simp [hmy.ne', hr.ne']
  have iK : Integrable K μ := (ii.add (integrable_const 2)).add im
  have iW : Integrable W μ := ((integrable_const 1).add (im.const_mul 2)).add im₂
  have hIntK : (∫ y, K y ∂μ) = ν/(ν-1) + 3 := by
    change (∫ y, ((m y)⁻¹ + 2) + m y ∂μ) = _
    have h := integral_add (ii.add (integrable_const 2)) im
    simp only [Pi.add_apply] at h
    rw [h, integral_add ii (integrable_const 2), hm, hInv, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    ring
  have hIntW : (∫ y, W y ∂μ) = 4 + 1/ν := by
    change (∫ y, (1+2*m y)+(m y)^2 ∂μ) = _
    have h := integral_add ((integrable_const 1).add (im.const_mul 2)) im₂
    simp only [Pi.add_apply] at h
    rw [h, integral_add (integrable_const 1) (im.const_mul 2), integral_const_mul, hm, hm₂,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  refine ⟨iK.congr hK.symm, (integral_congr_ae hK).trans hIntK,
    (iK.add (iW.const_mul _)).congr hW.symm, ?_⟩
  rw [integral_congr_ae hW, integral_add iK (iW.const_mul _), integral_const_mul, hIntK, hIntW]

/-- The factor mean and its complementary projection are bounded in the
horizontal energy. The common factor is the exact inverse CIR moment. -/
theorem gammaMeasure_mean_and_centered_horizontal_energy
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gammaMeasure ν rate))
    (hF : Integrable (fun y => (rate * y / ν) * (f y)^2) (gammaMeasure ν rate)) :
    let μ := gammaMeasure ν rate
    let m (y : ℝ) := rate * y / ν
    let avg := ∫ y, f y ∂μ
    Integrable f μ ∧ avg^2 ≤ (ν/(ν-1)) * (∫ y, m y * (f y)^2 ∂μ) ∧
      Integrable (fun y => m y * (f y - avg)^2) μ ∧
      (∫ y, m y * (f y - avg)^2 ∂μ) ≤ (ν/(ν-1)) * (∫ y, m y * (f y)^2 ∂μ) := by
  intro μ m avg
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let : NullSingletonClass μ := by dsimp only [μ, gammaMeasure]; infer_instance
  have hmpos : ∀ᵐ y ∂μ, 0 < m y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, μ.ae_ne (0 : ℝ)] with y hy hne
    exact div_pos (mul_pos hr (lt_of_le_of_ne hy hne.symm)) hν₀
  obtain ⟨hm, _, hInv⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  change (∫ y, m y ∂μ) = 1 at hm
  change (∫ y, (m y)⁻¹ ∂μ) = ν / (ν - 1) at hInv
  have im : Integrable m μ := by
    by_contra hi
    rw [integral_undef hi] at hm
    norm_num at hm
  have iInv : Integrable (fun y => (m y)⁻¹) μ := by
    by_contra hi
    rw [integral_undef hi] at hInv
    exact (div_pos hν₀ (sub_pos.mpr hν)).ne' hInv.symm
  have h := MeasureTheory.weighted_referenceMean_and_projection_sq_le μ im hm hmpos hf hF iInv
  simpa only [hInv] using h

end DufetelleMath.MathematicalFinance
