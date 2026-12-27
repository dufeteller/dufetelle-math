/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockCausalCalibrationC11
import DufetelleMath.MathematicalFinance.VarianceClockOccupationFrechet
import DufetelleMath.MathematicalFinance.VarianceClockTransformedFlow
import DufetelleMath.MathematicalFinance.VarianceClockPhysicalCoupling

/-! Locally Lipschitz calibration derivatives on the actual common-driver family. -/

open LSV MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

/-- The occupied moment inherits the causal square-integral bound
from the actual common-driver Lamperti paths. -/
theorem abs_varianceClockOccupation_sub_le_commonDriver
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) (hV : ∀ t, Integrable (fun ω => V ω t) μ)
    {m v₂ : ℝ} (hm : 0 ≤ m) (hv₂ : 0 ≤ v₂)
    (hMean : ∀ t, (∫ ω, V ω t ∂μ) ≤ m)
    (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hMoment : ∀ t, (∫ ω, (V ω t)^2 ∂μ) ≤ v₂^2)
    (J K X Z : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJm : Measurable J) (hKm : Measurable K) (hXm : Measurable X) (hZm : Measurable Z)
    (hJM : Martingale (fun t ω => J ω t) ℱ μ) (hKM : Martingale (fun t ω => K ω t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => K ω t))
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (f : ℝ → ℝ) (hf : Measurable f) {L Fmax upper bound : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, |f x| ≤ Fmax) (hFLip : ∀ x y, |f x-f y| ≤ L*|x-y|)
    (hu : 0 ≤ upper) (hb : 0 ≤ bound)
    (hRange : ∀ s, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (hBound : ∀ z, |a z| ≤ bound)
    (z₀ : Ω → ℝ)
    (hEqX : ∀ ω t, X ω t = z₀ ω+J ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (u (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (X ω (scalarTimeClamp d.T hT.le s)))
    (hEqZ : ∀ ω t, Z ω t = z₀ ω+K ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (Z ω (scalarTimeClamp d.T hT.le s)))
    (t : Icc (0 : ℝ) d.T) :
    let C := L*v₂*(2*(2*Real.sqrt m+2*upper*bound*v₂*Real.sqrt d.T))
    |varianceClockOccupation μ (fun ω => V ω t) (fun ω => X ω t) f -
      varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z ω t) f| ≤
      C*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),
        (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2) := by
  intro C
  let E := ∫ s in (0 : ℝ)..(t : ℝ),(u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2
  obtain ⟨hD,hBD⟩ := varianceClock_transformed_coupling_L2 hT μ ℱ W hW hWsq hW₂ u v V hVa hV₀ hV
    hm hv₂ hMean hV₂ hMoment J K X Z hJm hKm hXm hZm hJM hKM hJ hK hDa hCa' hSign
    (ContinuousMap.id ℝ) (hPlus := 1) (by norm_num) hu hb (by intro x y; simp) hRange hBound z₀ hEqX hEqZ t
  simp only [ContinuousMap.id_comp,mul_one] at hD hBD
  let D := fun ω => ‖scalarStoppedPath t (X ω-Z ω)‖
  let δ := fun ω => X ω t-Z ω t
  have hXt := (ContinuousMap.measurable_eval t).comp hXm
  have hZt := (ContinuousMap.measurable_eval t).comp hZm
  have hδ : AEStronglyMeasurable δ μ := (hXt.sub hZt).aestronglyMeasurable
  have hPoint (ω : Ω) : ‖δ ω‖ ≤ D ω := by
    simpa only [δ,D,scalarStoppedPath_apply,min_self,ContinuousMap.sub_apply] using
      (scalarStoppedPath t (X ω-Z ω)).norm_coe_le_norm t
  have hδ₂ : MemLp δ 2 μ := hD.mono' hδ (ae_of_all _ hPoint)
  have hVt : MemLp (fun ω => V ω t) 2 μ :=
    (memLp_two_iff_integrable_sq (hV t).aestronglyMeasurable).mpr (hV₂ t)
  have hN : lpNorm δ 2 μ = Real.sqrt (∫ ω,(δ ω)^2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hδ]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    rw [← one_div,Real.sqrt_eq_rpow]
  have hSqrt : Real.sqrt (∫ ω,(V ω t)^2 ∂μ) ≤ v₂ :=
    (Real.sqrt_le_sqrt (hMoment t)).trans_eq (Real.sqrt_sq hv₂)
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall t.2.1 (fun _ => sq_nonneg _)
  have hBoundD : lpNorm δ 2 μ ≤ (2*(2*Real.sqrt m+2*upper*bound*v₂*Real.sqrt d.T))*Real.sqrt E := by
    refine (lpNorm_mono_real hD hPoint).trans (hBD.trans ?_)
    change 2*(2*Real.sqrt m+2*upper*bound*v₂*Real.sqrt t.val)*Real.sqrt E ≤ _
    gcongr
    exact t.2.2
  have h := abs_varianceClockOccupation_sub_le (hV t) hVt hXt.aemeasurable hZt.aemeasurable hδ₂ hf hF hFLip
  change _ ≤ L*Real.sqrt (∫ ω,(V ω t)^2 ∂μ)*Real.sqrt (∫ ω,(δ ω)^2 ∂μ) at h
  rw [← hN] at h
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hSqrt hL) hBoundD
    lpNorm_nonneg (mul_nonneg hL hv₂)).trans_eq ?_)
  dsimp only [C,E]
  ring

/-- The actual common-driver Lamperti family calibrates a positive
variance target by a height curve with locally Lipschitz derivative. -/
theorem exists_varianceClock_commonDriver_calibration_localC11
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hCompl : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVm : Measurable V)
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ mmin mmax : ℝ} (hv₄ : 0 ≤ v₄) (hm : 0 < mmin)
    (hMean : ∀ t, (∫ ω,V ω t ∂μ) ∈ Icc mmin mmax)
    (hDV : ∀ t, Tendsto (fun s => ∫ ω, |V ω s-V ω t| ∂μ) (𝓝 t) (𝓝 0))
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ ∧ Real.sqrt (∫ ω,(V ω t)^2 ∂μ) ≤ v₂)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hFourth : ∀ t, (∫ ω,(V ω t)^4 ∂μ) ≤ v₄^4)
    (J Z : C(Icc (0 : ℝ) d.T, ℝ) → Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJm : ∀ u, Measurable (J u)) (hZm : ∀ u, Measurable (Z u))
    (hJM : ∀ u, Martingale (fun t ω => J u ω t) ℱ μ)
    (hJI : ∀ u, d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J u ω t))
    (z₀ : Ω → ℝ) {a a' f f' : ℝ → ℝ}
    (hDa : ∀ z, HasDerivAt a (a' z) z) (ha' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hf : Continuous f) (hf' : Continuous f')
    {La Ka Ba Lf Kf fmin fmax : ℝ} (hLa : 0 ≤ La) (hKa : 0 ≤ Ka) (hBa : 0 ≤ Ba)
    (hLf : 0 ≤ Lf) (hKf : 0 ≤ Kf) (hfmin : 0 < fmin)
    (hALip : ∀ x y, |a x-a y| ≤ La*|x-y|) (hADLip : ∀ x y, |a' x-a' y| ≤ Ka*|x-y|)
    (hABound : ∀ x, |a x| ≤ Ba) (hFRange : ∀ x, f x ∈ Icc fmin fmax) (hDfBound : ∀ x, |f' x| ≤ Lf)
    (hFLip : ∀ x z, |f x-f z| ≤ Lf*|x-z|)
    (hFTaylor : ∀ x z, |f z-f x-f' x*(z-x)| ≤ Kf*(z-x)^2)
    (g₀ : C(Icc (0 : ℝ) d.T, ℝ)) {R gmin gmax : ℝ} (hR : 0 < R) (hgmin : 0 < gmin)
    (hTarget : ∀ g ∈ Metric.ball g₀ R, ∀ t, g t ∈ Icc gmin gmax) :
    let cl := scalarTimeClamp d.T hT.le
    let P := C(Icc (0 : ℝ) d.T, ℝ)
    let occ := fun (v : P) t => varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z v ω t) f
    (∀ v ω t, Z v ω t = z₀ ω+J v ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (cl s))^2*V ω (cl s)*a (Z v ω (cl s))) →
    ∃ u : P → P, (∀ g ∈ Metric.ball g₀ R, (∀ t, 0 < u g t) ∧
        (∀ t, (u g t)^2*occ (u g) t = g t) ∧
        ∀ v, (∀ t, 0 < v t) → (∀ t, (v t)^2*occ v t = g t) → v = u g) ∧
      (∀ g ∈ Metric.ball g₀ R, HasFDerivAt u (fderiv ℝ u g) g) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ Metric.closedBall g₀ (R/4), ∀ g' ∈ Metric.closedBall g₀ (R/4),
        ‖fderiv ℝ u g'-fderiv ℝ u g‖ ≤ B*‖g'-g‖ := by
  intro cl P occ hEq
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hMm : mmin ≤ mmax := (hMean t₀).1.trans (hMean t₀).2
  have hMmax := hm.trans_le hMm
  have hfmax := hfmin.trans_le ((hFRange 0).1.trans (hFRange 0).2)
  have hgmax := hgmin.trans_le ((hTarget g₀ (Metric.mem_ball_self hR) t₀).1.trans
    (hTarget g₀ (Metric.mem_ball_self hR) t₀).2)
  have hv₂ : 0 ≤ v₂ := (Real.sqrt_nonneg _).trans (hV₂ t₀).2
  have hFintegrable (t : Icc (0 : ℝ) d.T) : Integrable (fun ω => V ω t) μ :=
    (hV₂ t).1.integrable (by norm_num)
  have hFBound (x : ℝ) : |f x| ≤ fmax := by
    rw [abs_of_nonneg (hfmin.le.trans (hFRange x).1)]
    exact (hFRange x).2
  let M (v : P) : P := ⟨occ v,continuous_varianceClockOccupation hFintegrable hDV
    (fun t => ((ContinuousMap.measurable_eval t).comp (hZm v)).aemeasurable)
    (ae_of_all _ fun ω => (Z v ω).continuous) hf hFBound⟩
  let lower := Real.sqrt (gmin/(fmax*mmax))
  let upper := Real.sqrt (gmax/(fmin*mmin))
  let radius := min (lower/2) upper
  let band : Set P := {v | ∀ t, v t ∈ Icc (lower/2) (2*upper)}
  let wide : Set P := {v | ∀ t, v t ∈ Icc 0 (3*upper)}
  have hLower : 0 < lower := Real.sqrt_pos.mpr (div_pos hgmin (mul_pos hfmax hMmax))
  have hUpper : 0 < upper := Real.sqrt_pos.mpr (div_pos hgmax (mul_pos hfmin hm))
  have hRadius : 0 < radius := lt_min (by positivity) hUpper
  have hNorm (v w : P) (hw : w ∈ Metric.ball v radius) (t : Icc (0 : ℝ) d.T) : |w t-v t| < radius := by
    rw [Metric.mem_ball,dist_eq_norm] at hw
    exact ((w-v).norm_coe_le_norm t).trans_lt hw
  have hInterior (v : P) (hv : ∀ t, v t ∈ Icc lower upper) : band ∈ 𝓝 v := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds v hRadius)
    intro w hw t
    have hDst := abs_lt.mp (hNorm v w hw t)
    have hRad₁ : radius ≤ lower/2 := min_le_left _ _
    have hRad₂ : radius ≤ upper := min_le_right _ _
    exact ⟨by linarith only [hDst.1,hRad₁,(hv t).1],by linarith only [hDst.2,hRad₂,(hv t).2]⟩
  have hWide (v : P) (hv : v ∈ band) : wide ∈ 𝓝 v := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds v hRadius)
    intro w hw t
    have hDst := abs_lt.mp (hNorm v w hw t)
    have hRad₁ : radius ≤ lower/2 := min_le_left _ _
    have hRad₂ : radius ≤ upper := min_le_right _ _
    exact ⟨by linarith only [hDst.1,hRad₁,(hv t).1],by linarith only [hDst.2,hRad₂,(hv t).2]⟩
  have hBandWide (v : P) (hv : v ∈ band) : v ∈ wide := mem_of_mem_nhds (hWide v hv)
  have hPos (v : P) (hv : v ∈ band) (t : Icc (0 : ℝ) d.T) : 0 < v t := by
    exact (div_pos hLower (by norm_num : 0 < (2 : ℝ))).trans_le (hv t).1
  have hMom (v : P) (_ : ∀ t, 0 < v t) (t : Icc (0 : ℝ) d.T) :
      M v t ∈ Icc (fmin*mmin) (fmax*mmax) := by
    change occ v t ∈ _
    obtain ⟨hL,hU⟩ := varianceClockOccupation_mem_Icc hfmin.le (hFintegrable t) (ae_of_all _ (fun ω => hV₀ ω t))
      ((ContinuousMap.measurable_eval t).comp (hZm v)).aemeasurable hf.measurable hFRange
    exact ⟨(mul_le_mul_of_nonneg_left (hMean t).1 hfmin.le).trans hL,
      hU.trans (mul_le_mul_of_nonneg_left (hMean t).2 hfmax.le)⟩
  let Ua := 3*upper
  have hUa : 0 ≤ Ua := by dsimp only [Ua]; positivity
  let K := Lf*v₂*(2*(2*Real.sqrt mmax+2*Ua*Ba*v₂*Real.sqrt d.T))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let A := Ka*Ua^2+4*La*Ua+2*Ba
  let N := 2*(Real.sqrt (Real.sqrt (576*v₂^2))+2*Ua*Ba*v₄*Real.sqrt d.T)
  let C := (Kf*v₂+Lf*A*d.T*v₄^2)*(1+N^2*d.T)
  let L := Lf*v₂*N*Real.sqrt d.T
  have hC : 0 ≤ C := by dsimp only [C,A,N]; positivity
  have hL : 0 ≤ L := by dsimp only [L,N]; positivity
  have hCausal (v : P) (hv : v ∈ band) (w : P) (hw : w ∈ band) (t : Icc (0 : ℝ) d.T) :
      |M v t-M w t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),
        (v (projIcc 0 d.T hT.le s)-w (projIcc 0 d.T hT.le s))^2) := by
    have hRange (s : Icc (0 : ℝ) d.T) : 0 ≤ v s ∧ v s ≤ Ua ∧ 0 ≤ w s ∧ w s ≤ Ua :=
      ⟨(hBandWide v hv s).1,(hBandWide v hv s).2,
      (hBandWide w hw s).1,(hBandWide w hw s).2⟩
    have hSecond (s : Icc (0 : ℝ) d.T) : (∫ ω,(V ω s)^2 ∂μ) ≤ v₂^2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hV₂ s).2 2
      simpa only [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using h
    exact abs_varianceClockOccupation_sub_le_commonDriver hT μ ℱ W hW hWsq hW₂ v w V hVa hV₀ hFintegrable
      hMmax.le hv₂ (fun s => (hMean s).2) (fun s => (hV₂ s).1.integrable_sq) hSecond
      (J v) (J w) (Z v) (Z w) (hJm v) (hJm w) (hZm v) (hZm w) (hJM v) (hJM w) (hJI v) (hJI w)
      hDa ha' hSign f hf.measurable hLf hFBound hFLip hUa hBa hRange hABound z₀ (hEq v) (hEq w) t
  have hTaylor (v : P) (hv : v ∈ band) : ∃ D : P →L[ℝ] P, ∀ w ∈ band,
      ‖M w-M v‖ ≤ L*‖w-v‖ ∧ ‖M w-M v-D (w-v)‖ ≤ C*‖w-v‖^2 := by
    obtain ⟨_,D,_,_,_,_,h⟩ := exists_varianceClockOccupation_hasFDerivAt_on_admissible hT μ ℱ hCompl
      W hW hWsq hW₂ V hVm hVa hV₀ hv₄ hV₂ hV₄ hFourth J Z hJm hZm hJM hJI z₀ hDa ha' hSign
      hf hf' hLa hKa hBa hUa hLf hKf hALip hADLip hABound hFBound hDfBound hFLip hFTaylor
      v M wide (hWide v hv)
      (fun w hw t => ⟨(hBandWide v hv t).1,(hBandWide v hv t).2,(hw t).1,(hw t).2⟩)
      (fun _ _ => rfl) hEq
    exact ⟨D,fun w hw => h w (hBandWide w hw)⟩
  exact exists_weightedVarianceCurve_calibration_localC11 hT.le M g₀ band hR hgmin (mul_pos hfmin hm)
    (mul_le_mul ((hFRange 0).1.trans (hFRange 0).2) hMm hm.le hfmax.le) hK hL hC hTarget hMom
    hInterior hPos hCausal hTaylor

/-- On a common factor and driver, every positive continuous target
has a neighborhood of exact calibrated heights with locally Lipschitz derivative. -/
theorem exists_varianceClock_calibration_localC11_from_driver
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVm : Measurable V)
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ mmin mmax : ℝ} (hv₄ : 0 ≤ v₄) (hm : 0 < mmin)
    (hMean : ∀ t, (∫ ω,V ω t ∂μ) ∈ Icc mmin mmax)
    (hDV : ∀ t, Tendsto (fun s => ∫ ω, |V ω s-V ω t| ∂μ) (𝓝 t) (𝓝 0))
    (hV₂ : ∀ t, MemLp (fun ω => V ω t) 2 μ ∧ Real.sqrt (∫ ω,(V ω t)^2 ∂μ) ≤ v₂)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hFourth : ∀ t, (∫ ω,(V ω t)^4 ∂μ) ≤ v₄^4)
    (z₀ : Ω → ℝ) (hz₀ : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] z₀)
    {a a' f f' : ℝ → ℝ}
    (hDa : ∀ z, HasDerivAt a (a' z) z) (ha' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (hf : Continuous f) (hf' : Continuous f')
    {La Ka Ba Lf Kf fmin fmax : ℝ} (hLa : 0 ≤ La) (hKa : 0 ≤ Ka) (hBa : 0 ≤ Ba)
    (hLf : 0 ≤ Lf) (hKf : 0 ≤ Kf) (hfmin : 0 < fmin)
    (hALip : ∀ x y, |a x-a y| ≤ La*|x-y|) (hADLip : ∀ x y, |a' x-a' y| ≤ Ka*|x-y|)
    (hABound : ∀ x, |a x| ≤ Ba) (hFRange : ∀ x, f x ∈ Icc fmin fmax) (hDfBound : ∀ x, |f' x| ≤ Lf)
    (hFLip : ∀ x z, |f x-f z| ≤ Lf*|x-z|)
    (hFTaylor : ∀ x z, |f z-f x-f' x*(z-x)| ≤ Kf*(z-x)^2)
    (g₀ : C(Icc (0 : ℝ) d.T, ℝ)) (hg₀ : ∀ t, 0 < g₀ t) :
    let cl := scalarTimeClamp d.T hT.le
    let P := C(Icc (0 : ℝ) d.T, ℝ)
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ J Z : P → Ω → P,
      (∀ v, Measurable (J v) ∧ Martingale (fun t ω => J v ω t) ℱc μ ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱc W
          (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => J v ω t) ∧
        Measurable (Z v) ∧ StronglyAdapted ℱc (fun t ω => Z v ω t) ∧
        ∀ ω t, Z v ω t = z₀ ω+J v ω t-∫ s in (0 : ℝ)..(t : ℝ),
          (v (cl s))^2*V ω (cl s)*a (Z v ω (cl s))) ∧
      ∃ R > 0, ∃ u : P → P,
        (∀ g ∈ Metric.ball g₀ R, (∀ t, 0 < u g t) ∧
          (∀ t, (u g t)^2*varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z (u g) ω t) f = g t) ∧
          ∀ v, (∀ t, 0 < v t) →
            (∀ t, (v t)^2*varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z v ω t) f = g t) → v = u g) ∧
        (∀ g ∈ Metric.ball g₀ R, HasFDerivAt u (fderiv ℝ u g) g) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ Metric.closedBall g₀ (R/4), ∀ g' ∈ Metric.closedBall g₀ (R/4),
          ‖fderiv ℝ u g'-fderiv ℝ u g‖ ≤ B*‖g'-g‖ := by
  classical
  intro cl P ℱc
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hFintegrable (t : Icc (0 : ℝ) d.T) : Integrable (fun ω => V ω t) μ := (hV₂ t).1.integrable (by norm_num)
  have hChoose (v : P) := exists_varianceClock_transformed_spot d hT μ ℱ W hW hWsq hW₂ hWc
    v V hVm hVa hV₀ hFintegrable (fun t => (hMean t).2) z₀ hz₀ hDa ha' hSign hLa hBa hALip hABound
  choose J Z hJm hJM hJI hZm hZa hEq using hChoose
  refine ⟨J,Z,fun v => ⟨hJm v,hJM v,hJI v,hZm v,hZa v,hEq v⟩,?_⟩
  obtain ⟨tMin,_,hMin⟩ := isCompact_univ.exists_isMinOn ⟨t₀,mem_univ _⟩ g₀.continuous.continuousOn
  obtain ⟨tMax,_,hMax⟩ := isCompact_univ.exists_isMaxOn ⟨t₀,mem_univ _⟩ g₀.continuous.continuousOn
  let R := g₀ tMin/2
  have hR : 0 < R := div_pos (hg₀ tMin) (by norm_num)
  let gMax := g₀ tMax+R
  have hTarget (g : P) (hg : g ∈ Metric.ball g₀ R) (t : Icc (0 : ℝ) d.T) : g t ∈ Icc R gMax := by
    rw [Metric.mem_ball,dist_eq_norm] at hg
    have hGap := abs_lt.mp (((g-g₀).norm_coe_le_norm t).trans_lt hg)
    change -R < g t-g₀ t ∧ g t-g₀ t < R at hGap
    have hMin' : g₀ tMin ≤ g₀ t := hMin (mem_univ t)
    have hMax' : g₀ t ≤ g₀ tMax := hMax (mem_univ t)
    dsimp only [R,gMax] at *
    exact ⟨by linarith only [hGap.1,hMin'],by linarith only [hGap.2,hMax']⟩
  have hVca : StronglyAdapted ℱc (fun t ω => V ω t) := fun t => (hVa t).mono (le_relativeCompletedFiltration μ ℱ t)
  refine ⟨R,hR,?_⟩
  exact exists_varianceClock_commonDriver_calibration_localC11 hT μ ℱc
    (relativeCompletedFiltration_idempotent μ ℱ) W (martingale_relativeCompleted μ ℱ W hW)
    (martingale_relativeCompleted μ ℱ _ hWsq) hW₂ V hVm hVca hV₀ hv₄ hm hMean hDV hV₂ hV₄ hFourth
    J Z hJm hZm hJM hJI z₀ hDa ha' hSign hf hf' hLa hKa hBa hLf hKf hfmin hALip hADLip hABound hFRange
    hDfBound hFLip hFTaylor g₀ hR hR hTarget hEq

end DufetelleMath.MathematicalFinance
