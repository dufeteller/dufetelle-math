/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockPhysicalCoupling
import DufetelleMath.MathematicalFinance.VarianceClockItoFourthNoise

/-! Fourth-moment path coupling for the common-factor variance-clock flow. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

private theorem norm_rpow_four_eq (x : ℝ) : ‖x‖^((4 : ℝ≥0∞).toReal) = x^4 := by
  rw [ENNReal.toReal_ofNat,Real.norm_eq_abs,show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,Real.rpow_natCast]
  calc
    _ = (|x|^2)^2 := by rw [← pow_mul]
    _ = _ := by rw [sq_abs,← pow_mul]

private theorem fourth_moment_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : AEStronglyMeasurable f μ) (hi : Integrable (fun ω => (f ω)^4) μ) :
    MemLp f 4 μ :=
  (integrable_norm_rpow_iff h (by norm_num) (by norm_num)).mp (by
    simpa only [norm_rpow_four_eq] using hi)

private theorem lpNorm_four_eq_sqrt_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : AEStronglyMeasurable f μ) :
    lpNorm f 4 μ = Real.sqrt (Real.sqrt (∫ ω, (f ω)^4 ∂μ)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h]
  have h4 (x : ℝ) : |x| ^ (4 : ℝ) = x^4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,Real.rpow_natCast,
      show (4 : ℕ) = 2*2 from rfl,pow_mul,pow_mul,sq_abs]
  simp only [Real.norm_eq_abs,ENNReal.toReal_ofNat,h4]
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (integral_nonneg (fun _ => by positivity))]
  norm_num

/-- The path comparison on the full band also holds in L⁴ when the
factor has a bounded fourth moment. This allows taking expectations
of quadratic path errors weighted by the factor. -/
theorem varianceClock_transformed_coupling_L4
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ : ℝ} (hv₄ : 0 ≤ v₄)
    (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hMoment₂ : ∀ t, (∫ ω, (V ω t)^2 ∂μ) ≤ v₂^2)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hMoment₄ : ∀ t, (∫ ω, (V ω t)^4 ∂μ) ≤ v₄^4)
    (J K X Z : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hJm : Measurable J) (hKm : Measurable K)
    (hXm : Measurable X) (hZm : Measurable Z)
    (hJM : Martingale (fun t ω => J ω t) ℱ μ) (hKM : Martingale (fun t ω => K ω t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => K ω t))
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (G : C(ℝ,ℝ)) {hPlus upper bound : ℝ}
    (hh : 0 ≤ hPlus) (hu : 0 ≤ upper) (hb : 0 ≤ bound)
    (hG : ∀ x y, |G x-G y| ≤ hPlus*|x-y|)
    (hRange : ∀ s, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (hBound : ∀ z, |a z| ≤ bound) (z₀ : Ω → ℝ)
    (hEqX : ∀ ω t, X ω t = z₀ ω+J ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (u (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (X ω (scalarTimeClamp d.T hT.le s)))
    (hEqZ : ∀ ω t, Z ω t = z₀ ω+K ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (Z ω (scalarTimeClamp d.T hT.le s))) :
    let E := ∫ s in Ioc (0 : ℝ) d.T,
      (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2
    let D := fun ω => ‖G.comp (X ω)-G.comp (Z ω)‖
    MemLp D 4 μ ∧ lpNorm D 4 μ ≤
      2*hPlus*(Real.sqrt (Real.sqrt (576*v₂^2))+2*upper*bound*v₄*Real.sqrt d.T)*Real.sqrt E := by
  intro E D
  let tT : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let cl := scalarTimeClamp d.T hT.le
  let N := fun ω => ‖J ω-K ω‖
  let A := fun ω => ∫ r in Ioc 0 d.T,(V ω (cl r))^2
  let Q := fun ω => Real.sqrt (A ω)
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨hNI,hNB⟩ := varianceClock_Ito_noise_difference_fourth_maximal hT μ ℱ hc W hW hWsq hW₂
    u v V hVa hV₀ hV₂ hMoment₂ J K hJM hKM hJ hK
  have hNm : AEStronglyMeasurable N μ := (hJm.sub hKm).norm.aestronglyMeasurable
  have hN := fourth_moment_memLp hNm hNI
  have hNoise : lpNorm N 4 μ ≤ Real.sqrt (Real.sqrt (576*v₂^2))*Real.sqrt E := by
    rw [lpNorm_four_eq_sqrt_sqrt_integral hNm]
    calc
      _ ≤ Real.sqrt (Real.sqrt ((576*v₂^2)*E^2)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hNB)
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 576*v₂^2),Real.sqrt_sq hE,
          Real.sqrt_mul (Real.sqrt_nonneg _)]
  let VV := fun ω => (V ω)^2
  have hVVa : StronglyAdapted ℱ (fun t ω => VV ω t) := fun t => (hVa t).pow 2
  obtain ⟨hA,hAB⟩ := varianceClock_quadraticClock_second_moment hT μ ℱ
    (ContinuousMap.const _ 1) VV hVVa (fun ω s => sq_nonneg _)
    (v₂ := v₄^2) (fun t => by simpa only [VV,ContinuousMap.pow_apply,← pow_mul] using hV₄ t)
    (fun t => by simpa only [VV,ContinuousMap.pow_apply,← pow_mul] using hMoment₄ t) tT
  have hAi : MemLp A 2 μ := by
    simpa only [A,cl,VV,tT,ContinuousMap.const_apply,ContinuousMap.pow_apply,one_pow,one_mul] using hA
  have hAB' : (∫ ω,(A ω)^2 ∂μ) ≤ v₄^4*d.T^2 := by
    simpa [A,cl,VV,tT,← pow_mul,MeasureTheory.measureReal_def,Real.volume_Ioc,hT.le] using hAB
  have hQm : AEStronglyMeasurable Q μ := Real.continuous_sqrt.comp_aestronglyMeasurable hAi.aestronglyMeasurable
  have hQ4 (ω : Ω) : (Q ω)^4 = (A ω)^2 := by
    rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  have hQ := fourth_moment_memLp hQm (by simpa only [hQ4] using hAi.integrable_sq)
  have hFactor : lpNorm Q 4 μ ≤ v₄*Real.sqrt d.T := by
    rw [lpNorm_four_eq_sqrt_sqrt_integral hQm]
    calc
      _ ≤ Real.sqrt (Real.sqrt (v₄^4*d.T^2)) := by
        simp only [hQ4]
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hAB')
      _ = _ := by
        rw [show (v₄^4) = (v₄^2)^2 by ring,Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hT.le,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv₄]
  have hGPath (P : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hP : Measurable P) :
      Measurable (fun ω => G.comp (P ω)) :=
    ContinuousMap.measurable_iff_eval.mpr (fun s =>
      G.continuous.measurable.comp ((ContinuousMap.measurable_eval s).comp hP))
  have hDm : AEStronglyMeasurable D μ := ((hGPath X hXm).sub (hGPath Z hZm)).norm.aestronglyMeasurable
  have hC₀ : 0 ≤ 2*upper*bound*Real.sqrt E := by positivity
  have hPath : ∀ᵐ ω ∂μ, |D ω| ≤ 2*hPlus*(N ω+2*upper*bound*Real.sqrt E*Q ω) := by
    have hTop (f : C(Icc (0 : ℝ) d.T, ℝ)) : scalarStoppedPath tT f = f := by
      ext t
      have h : t ≤ tT := t.2.2
      rw [scalarStoppedPath_apply,min_eq_left h]
    refine ae_of_all _ (fun ω => ?_)
    rw [abs_of_nonneg (norm_nonneg _)]
    simpa only [D,N,Q,A,E,cl,tT,hTop,intervalIntegral.integral_of_le hT.le] using
      norm_varianceClock_path_coupling_le hT u v (V ω) (X ω) (Z ω) (J ω) (K ω)
        (hV₀ ω) hDa hCa' hSign G hh hu hb hG hRange hBound (z₀ ω) (hEqX ω) (hEqZ ω) tT
  obtain ⟨hi,hBound⟩ := varianceClock_coupling_lp (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    hDm hN hQ hh hC₀ hNoise hFactor hPath
  exact ⟨hi,hBound.trans_eq (by ring)⟩

end DufetelleMath.MathematicalFinance
