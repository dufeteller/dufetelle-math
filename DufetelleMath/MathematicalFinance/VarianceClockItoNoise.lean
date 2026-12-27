/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockCoupling
import LSV.LocalizedContinuousIntegralConstruction
import LSV.ScalarNaturalPathFiltration
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite-energy stochastic forcing for the variance-clock Lamperti equation. -/

open LSV MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The squared energy of a deterministic height times the square
root of a nonnegative factor is bounded by the factor's mean bound
times the calendar energy of the height. -/
theorem varianceClock_noiseEnergy_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T m : ℝ}
    {V : ℝ → Ω → ℝ} (hVm : Measurable (Function.uncurry V)) (u : ℝ → ℝ) (hu : Continuous u)
    (hV₀ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂μ, 0 ≤ V t ω)
    (hV : ∀ t ∈ Ioc (0 : ℝ) T, Integrable (V t) μ)
    (hMean : ∀ t ∈ Ioc (0 : ℝ) T, (∫ ω, V t ω ∂μ) ≤ m) :
    let f := fun z : Ω × ℝ => (u z.2 * Real.sqrt (V z.2 z.1))^2
    let ν := volume.restrict (Ioc (0 : ℝ) T)
    Integrable f (μ.prod ν) ∧
      (∫ z, f z ∂μ.prod ν) ≤ m*(∫ s in Ioc (0 : ℝ) T, (u s)^2) := by
  intro f ν
  let _ : IsFiniteMeasure ν := by
    constructor
    simp [ν,Real.volume_Ioc]
  let g := fun z : ℝ × Ω => (u z.1*Real.sqrt (V z.1 z.2))^2
  have hG : Measurable g :=
    ((hu.measurable.comp measurable_fst).mul (Real.continuous_sqrt.measurable.comp hVm)).pow_const 2
  have hG₀ (z : ℝ × Ω) : 0 ≤ g z := sq_nonneg _
  have hGForm (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) :
      (fun ω => g (s,ω)) =ᵐ[μ] fun ω => (u s)^2*V s ω :=
    (hV₀ s hs).mono (fun ω h => by change (u s * Real.sqrt (V s ω))^2 = _; rw [mul_pow,Real.sq_sqrt h])
  have hDomin (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) :
      ‖∫ ω, ‖g (s,ω)‖ ∂μ‖ ≤ (u s)^2*m := by
    have hIn : (fun ω => ‖g (s,ω)‖) =ᵐ[μ] (fun ω => (u s)^2*V s ω) :=
      (hGForm s hs).mono (fun ω h => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hG₀ (s,ω))] using h)
    have hProd₀ : 0 ≤ ∫ ω, (u s)^2*V s ω ∂μ :=
      integral_nonneg_of_ae ((hV₀ s hs).mono (fun ω h => mul_nonneg (sq_nonneg _) h))
    rw [integral_congr_ae hIn, Real.norm_eq_abs, abs_of_nonneg hProd₀,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hMean s hs) (sq_nonneg _)
  have hDomInt : Integrable (fun s => (u s)^2*m) ν :=
    ((hu.pow 2).mul continuous_const).intervalIntegrable 0 T |>.1
  have hGi : Integrable g (ν.prod μ) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr ?_, hDomInt.mono' ?_ ?_⟩
    · exact ae_of_all _ (fun s hs => ((hV s hs).const_mul ((u s)^2)).congr (hGForm s hs).symm)
    · exact (hG.norm.aestronglyMeasurable (μ := ν.prod μ)).integral_prod_right'
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hDomin)
  have hf : Integrable f (μ.prod ν) := hGi.swap
  refine ⟨hf, ?_⟩
  have hTime : (∫ z, f z ∂μ.prod ν) = ∫ s, ∫ ω, g (s,ω) ∂μ ∂ν :=
    (integral_prod_swap g).trans (integral_prod g hGi)
  rw [hTime]
  have hBound : ∀ᵐ s ∂ν, (∫ ω, g (s,ω) ∂μ) ≤ (u s)^2*m :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun s hs => by
      rw [integral_congr_ae (hGForm s hs),integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hMean s hs) (sq_nonneg _)))
  calc
    _ ≤ ∫ s, (u s)^2*m ∂ν := integral_mono_ae hGi.integral_prod_left hDomInt hBound
    _ = _ := by rw [integral_mul_const,mul_comm]

private theorem varianceClock_progressive_noise {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (u : C(Icc (0 : ℝ) T, ℝ)) {V : Icc (0 : ℝ) T → Ω → ℝ}
    (hV : IsStronglyProgressive ℱ V) :
    IsStronglyProgressive ℱ (fun t ω => u t * Real.sqrt (V t ω)) := by
  have hu : IsStronglyProgressive ℱ (fun t (_ : Ω) => u t) := by
    intro s
    exact (u.continuous.measurable.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  exact hu.mul (fun s => Real.continuous_sqrt.comp_stronglyMeasurable (hV s))

/-- The finite-energy Itô construction applies to the variance-clock
noise for each continuous deterministic height. -/
theorem exists_varianceClock_Ito_noise
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (u : C(Icc (0 : ℝ) d.T, ℝ)) (V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hVprog : IsStronglyProgressive ℱ V)
    (hV₀ : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ V t ω) (hV : ∀ t, Integrable (V t) μ)
    {m : ℝ} (hMean : ∀ t, (∫ ω, V t ω ∂μ) ≤ m) :
    ∃ J : Ω → C(Icc (0 : ℝ) d.T, ℝ), Measurable J ∧
      Martingale (fun t ω => J ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
        (d.progressiveRealExtension hT.le (fun t ω => u t * Real.sqrt (V t ω))) (fun t ω => J ω t) := by
  let U := fun t ω => u t * Real.sqrt (V t ω)
  let eV := d.progressiveRealExtension hT.le V
  let eu := fun s => u (scalarTimeClamp d.T hT.le s)
  have hVMeas : Measurable (Function.uncurry eV) :=
    d.progressiveRealExtension_measurable hT.le ℱ V hVprog
  have heu : Continuous eu := u.continuous.comp (scalarTimeClamp _ _).continuous
  have hUp := varianceClock_progressive_noise ℱ u hVprog
  have hAbs := varianceClock_noiseEnergy_le (μ := μ) (m := m) (T := d.T) hVMeas eu heu
    (fun s _ => hV₀ (scalarTimeClamp d.T hT.le s))
    (fun s _ => hV (scalarTimeClamp d.T hT.le s))
    (fun s _ => hMean (scalarTimeClamp d.T hT.le s))
  have hUmeas := d.progressiveRealExtension_measurable hT.le ℱ U hUp
  have hJ : MemLp (fun w : Ω × ℝ => d.progressiveRealExtension hT.le U w.2 w.1) 2
      (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    (memLp_two_iff_integrable_sq (hUmeas.comp measurable_swap).aestronglyMeasurable).mpr hAbs.1
  exact d.exists_continuous_finiteEnergyItoIntegral_of_progressive hT μ ℱ W hW hWsq hW₂ hWc U hUp hJ

/-- On a common unit-clock driver the true Itô isometry bounds the
noise difference by the mean-factor budget times the causal square
integral of the height difference, up to each time on the band. -/
theorem varianceClock_Ito_noise_difference_energy
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hVprog : IsStronglyProgressive ℱ V)
    (hV₀ : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ V t ω) (hV : ∀ t, Integrable (V t) μ)
    {m : ℝ} (hMean : ∀ t, (∫ ω, V t ω ∂μ) ≤ m)
    {J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V t ω))) J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V t ω))) K)
    (t : Icc (0 : ℝ) d.T) :
    (∫ ω, (J t ω-K t ω)^2 ∂μ) ≤ m*
      (∫ s in Ioc (0 : ℝ) t.1, (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2) := by
  let eV := d.progressiveRealExtension hT.le V
  let du := fun s => u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s)
  let f := fun z : Ω × ℝ => (du z.2*Real.sqrt (eV z.2 z.1))^2
  let ν := volume.restrict (Ioc (0 : ℝ) t.1)
  let _ : IsFiniteMeasure ν := by
    constructor
    simp [ν,Real.volume_Ioc]
  have hVM : Measurable (Function.uncurry eV) :=
    d.progressiveRealExtension_measurable hT.le ℱ V hVprog
  have hdu : Continuous du :=
    (u.continuous.sub v.continuous).comp (scalarTimeClamp _ _).continuous
  have hEnergy := varianceClock_noiseEnergy_le (μ := μ) (T := t.1) hVM du hdu
    (fun s _ => hV₀ _) (fun s _ => hV _) (fun s _ => hMean _)
  have hiso := hJ.difference_isometry (hT := hT) hK hW hWsq hW₂ t
  have he : (∫ ω, (J t ω-K t ω)^2 ∂μ) = ∫ z, f z ∂μ.prod ν := by
    rw [hiso,integral_prod _ hEnergy.1]
    apply integral_congr_ae
    exact ae_of_all _ (fun ω => by
      apply integral_congr_ae
      exact ae_of_all _ (fun s => by
        simp only [OriginalLSVCoefficientValues.progressiveRealExtension, du, eV, sub_mul]))
  exact he.le.trans hEnergy.2

/-- At each time, Doob and the finite-energy isometry bound the
supremum of the actual noise difference up to that time. -/
theorem varianceClock_Ito_noise_difference_maximal
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hVprog : IsStronglyProgressive ℱ V)
    (hV₀ : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ V t ω) (hV : ∀ t, Integrable (V t) μ)
    {m : ℝ} (hMean : ∀ t, (∫ ω, V t ω ∂μ) ≤ m)
    (J K : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hJm : Measurable J) (hKm : Measurable K)
    (hJM : Martingale (fun t ω => J ω t) ℱ μ) (hKM : Martingale (fun t ω => K ω t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V t ω))) (fun t ω => J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V t ω))) (fun t ω => K ω t))
    (t : Icc (0 : ℝ) d.T) :
    MemLp (fun ω => ‖scalarStoppedPath t (J ω-K ω)‖) 2 μ ∧
    lpNorm (fun ω => ‖scalarStoppedPath t (J ω-K ω)‖) 2 μ ≤
      2*Real.sqrt (m*(∫ s in Ioc (0 : ℝ) t.1,
        (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2)) := by
  let tT : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let _ : Nonempty (Icc (0 : ℝ) d.T) := ⟨tT⟩
  let N := fun ω => scalarStoppedPath t (J ω-K ω)
  have hNm : Measurable N := (scalarStoppedPath_continuous t).measurable.comp (hJm.sub hKm)
  have hM := hJM.sub hKM
  have hNM : Martingale (fun s ω => N ω s) ℱ μ := by
    change Martingale (fun s ω => J ω (min s t)-K ω (min s t)) ℱ μ
    refine ⟨fun s => (hM.stronglyAdapted (min s t)).mono (ℱ.mono (min_le_left s t)), ?_⟩
    intro s r hsr
    change μ[(fun ω => J ω (min r t)-K ω (min r t)) | ℱ s] =ᵐ[μ]
      (fun ω => J ω (min s t)-K ω (min s t))
    by_cases hst : s ≤ t
    · rw [min_eq_left hst]
      exact hM.condExp_ae_eq (le_min hsr hst)
    · have hts : t ≤ s := le_of_not_ge hst
      rw [min_eq_right hts,min_eq_right (hts.trans hsr)]
      exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
        ((hM.stronglyAdapted t).mono (ℱ.mono hts)) (hM.integrable t))
  have htT : min tT t = t := min_eq_right t.2.2
  have hInt : MemLp (fun ω => N ω tT) 2 μ := by
    simp only [N,scalarStoppedPath_apply,ContinuousMap.sub_apply,htT]
    exact (hJ.integral_memLp t).sub (hK.integral_memLp t)
  have hE := varianceClock_Ito_noise_difference_energy hT hW hWsq hW₂ u v V hVprog hV₀ hV hMean hJ hK t
  have hEnd : (∫ ω, (N ω tT)^2 ∂μ) ≤ m*(∫ s in Ioc (0 : ℝ) t.1,
      (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2) := by
    simpa only [N,scalarStoppedPath_apply,ContinuousMap.sub_apply,Pi.sub_apply,htT] using hE
  exact varianceClock_noise_maximal_L2 μ ℱ N hNm hNM tT (fun s => s.2.2) hInt
    (d.scalarNormalizationGrid hT.le)
    (fun n => n+1) (d.scalarNormalizationGrid_monotone hT) (d.scalarNormalizationGrid_end hT)
    (d.scalarNormalizationGrid_approximates hT) hEnd

/-- The quadratic compensator of the transformed noise is the
actual occupation clock with density equal to the factor times
the square of the deterministic height. -/
theorem varianceClock_Ito_noise_square_compensator
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hV₀ : ∀ ω t, 0 ≤ V ω t)
    (J : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJM : Martingale (fun t ω => J ω t) (relativeCompletedFiltration μ ℱ) μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t)) :
    let A := fun (t : Icc (0 : ℝ) d.T) ω => ∫ s in (0 : ℝ)..(t : ℝ),
      (u (scalarTimeClamp d.T hT.le s))^2*V ω (scalarTimeClamp d.T hT.le s)
    StronglyAdapted (relativeCompletedFiltration μ ℱ) A ∧
      Martingale (fun t ω => (J ω t)^2-A t ω) (relativeCompletedFiltration μ ℱ) μ ∧
      ∀ ω, Continuous (fun t => A t ω) ∧ Monotone (fun t => A t ω) := by
  intro A
  let F := d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))
  have hDensity (s : ℝ) (ω : Ω) : (F s ω)^2 =
      (u (scalarTimeClamp d.T hT.le s))^2*V ω (scalarTimeClamp d.T hT.le s) := by
    simp only [F,OriginalLSVCoefficientValues.progressiveRealExtension,mul_pow,Real.sq_sqrt (hV₀ ω _)]
  have hA : (fun (t : Icc (0 : ℝ) d.T) ω => ∫ s in Ioc (0 : ℝ) t.1, (F s ω)^2) = A := by
    funext t ω
    simp only [A,hDensity,intervalIntegral.integral_of_le t.2.1]
  obtain ⟨hAdapt,hMart,_⟩ := hJ.actual_square_compensator (hT := hT) hJM.stronglyAdapted
    (martingale_relativeCompleted μ ℱ W hW) (martingale_relativeCompleted μ ℱ _ hWsq) hW₂
  rw [relativeCompletedFiltration_idempotent, hA] at hAdapt
  have hTerm : (fun (t : Icc (0 : ℝ) d.T) ω => (J ω t)^2-
      ∫ s in Ioc (0 : ℝ) t.1, (F s ω)^2) = fun t ω => (J ω t)^2-A t ω := by
    funext t ω
    rw [← congrFun (congrFun hA t) ω]
  rw [relativeCompletedFiltration_idempotent, hTerm] at hMart
  refine ⟨hAdapt,hMart,fun ω => ?_⟩
  let f := fun s => (u (scalarTimeClamp d.T hT.le s))^2*V ω (scalarTimeClamp d.T hT.le s)
  have hf : Continuous f :=
    (u.continuous.comp (scalarTimeClamp _ _).continuous |>.pow 2).mul
      ((V ω).continuous.comp (scalarTimeClamp _ _).continuous)
  have hf₀ (s : ℝ) : 0 ≤ f s := mul_nonneg (sq_nonneg _) (hV₀ ω _)
  constructor
  · exact (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0).comp
      continuous_subtype_val
  · intro s t hst
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hf.intervalIntegrable 0 s.1) (hf.intervalIntegrable s.1 t.1)
    have hPos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hst hf₀
    change (∫ r in (0 : ℝ)..s.1, f r) ≤ ∫ r in (0 : ℝ)..t.1, f r
    linarith only [hAdd,hPos]

/-- Recentring a continuous path at a cell start costs at most twice
the uniform norm of the original path. -/
theorem norm_varianceClock_recentered_path_le
    {I : Type*} [TopologicalSpace I] [CompactSpace I] (F : C(I,ℝ)) (a : I) :
    ‖F-ContinuousMap.const I (F a)‖ ≤ 2*‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  change |F s-F a| ≤ _
  exact (abs_sub _ _).trans ((add_le_add (F.norm_coe_le_norm s) (F.norm_coe_le_norm a)).trans_eq (by ring))

/-- Recentering at a fixed time costs at most a factor two in a finite
moment norm of the supremum of the path. -/
theorem lpNorm_varianceClock_recentered_path_le
    {Ω I : Type*} [MeasurableSpace Ω] [TopologicalSpace I] [CompactSpace I]
    [LocallyCompactSpace I] [SecondCountableTopology I]
    {μ : Measure Ω} {p : ℝ≥0∞} (F : Ω → C(I,ℝ)) (hF : Measurable F)
    (hLp : MemLp (fun ω => ‖F ω‖) p μ) (a : I) :
    let D := fun ω => ‖F ω-ContinuousMap.const I (F ω a)‖
    MemLp D p μ ∧ lpNorm D p μ ≤ 2*lpNorm (fun ω => ‖F ω‖) p μ := by
  intro D
  have hEval (s : I) : Measurable (fun ω => F ω s) := (ContinuousMap.measurable_eval s).comp hF
  have hmD : Measurable D := by
    have hm : Measurable (fun ω => F ω-ContinuousMap.const I (F ω a)) :=
      ContinuousMap.measurable_iff_eval.mpr (fun s => (hEval s).sub (hEval a))
    exact hm.norm
  have hDom (ω : Ω) : ‖D ω‖ ≤ 2*‖F ω‖ := by
    change ‖‖F ω-ContinuousMap.const I (F ω a)‖‖ ≤ 2*‖F ω‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_varianceClock_recentered_path_le (F ω) a
  have hG : MemLp (fun ω => (2 : ℝ)*‖F ω‖) p μ := hLp.const_mul 2
  have hTwo : lpNorm (fun ω => (2 : ℝ)*‖F ω‖) p μ = 2*lpNorm (fun ω => ‖F ω‖) p μ := by
    change lpNorm ((2 : ℝ) • fun ω => ‖F ω‖) p μ = _
    rw [lpNorm_const_smul]
    norm_num [Real.norm_eq_abs]
  exact ⟨hG.mono' hmD.aestronglyMeasurable (ae_of_all _ hDom),
    (lpNorm_mono_real hG hDom).trans_eq hTwo⟩

/-- The actual driver contribution to a height shock on any fixing cell
is bounded in L² by the L² calendar size of that shock. -/
theorem varianceClock_Ito_noise_difference_recentered_L2
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t z => (W t z)^2-t.val) ℱ μ) (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T,ℝ)) (V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hVprog : IsStronglyProgressive ℱ V)
    (hV₀ : ∀ t, ∀ᵐ z ∂μ, 0 ≤ V t z) (hV : ∀ t, Integrable (V t) μ)
    {m : ℝ} (hMean : ∀ t, (∫ z,V t z ∂μ) ≤ m)
    (J K : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hJm : Measurable J) (hKm : Measurable K)
    (hJM : Martingale (fun t z => J z t) ℱ μ) (hKM : Martingale (fun t z => K z t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t z => u t*Real.sqrt (V t z))) (fun t z => J z t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t z => v t*Real.sqrt (V t z))) (fun t z => K z t))
    (a : Icc (0 : ℝ) d.T) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let D := fun z => ‖(J z-K z)-ContinuousMap.const I (J z a-K z a)‖
    MemLp D 2 μ ∧ lpNorm D 2 μ ≤ 4*Real.sqrt m*
      Real.sqrt (∫ s in (0 : ℝ)..d.T,(u (cl s)-v (cl s))^2) := by
  intro I cl D
  let tT : I := ⟨d.T,hT.le,le_rfl⟩
  let F := fun z => J z-K z
  have hTstop (z : Ω) : scalarStoppedPath tT (F z) = F z := by
    ext s
    exact congrArg (F z) (min_eq_left s.2.2)
  obtain ⟨hMax,hB⟩ := varianceClock_Ito_noise_difference_maximal hT μ ℱ W hW hWsq hW₂
    u v V hVprog hV₀ hV hMean J K hJm hKm hJM hKM hJ hK tT
  change _ ∧ lpNorm D 2 μ ≤ _
  change MemLp (fun z => ‖scalarStoppedPath tT (F z)‖) 2 μ at hMax
  simp_rw [hTstop] at hMax
  have hMaxBound : lpNorm (fun z => ‖F z‖) 2 μ ≤
      2*Real.sqrt (m*(∫ s in (0 : ℝ)..d.T,(u (cl s)-v (cl s))^2)) := by
    rw [intervalIntegral.integral_of_le hT.le]
    change lpNorm (fun z => ‖scalarStoppedPath tT (F z)‖) 2 μ ≤ _ at hB
    simpa only [hTstop] using hB
  have hm : 0 ≤ m := (integral_nonneg_of_ae (hV₀ tT)).trans (hMean tT)
  obtain ⟨hLp,hSize⟩ := lpNorm_varianceClock_recentered_path_le F (hJm.sub hKm) hMax a
  refine ⟨hLp,?_⟩
  refine hSize.trans ((mul_le_mul_of_nonneg_left hMaxBound (by norm_num)).trans_eq ?_)
  rw [Real.sqrt_mul hm]
  ring

end DufetelleMath.MathematicalFinance
