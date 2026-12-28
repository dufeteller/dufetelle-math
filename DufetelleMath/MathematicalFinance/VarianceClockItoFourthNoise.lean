/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockItoNoise
import Foundations.Probability.PositiveOccupationAverage
import LSV.StrongExistence.ScalarMartingaleFourthClockBudget
import LSV.FiniteEnergyItoTransformData
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fourth moments of the Itô noise on a common-factor variance clock. -/

open Filter LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

/-- The quadratic clock of a deterministic height times a nonnegative
factor has a second-moment bound controlled by the squared time
energy of the height and the uniform second moment of the factor. -/
theorem varianceClock_quadraticClock_second_moment
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (u : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ : ℝ} (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hMoment : ∀ t, (∫ ω, (V ω t)^2 ∂μ) ≤ v₂^2)
    (t : Icc (0 : ℝ) d.T) :
    let cl := scalarTimeClamp d.T hT.le
    let A := fun ω => ∫ s in Ioc (0 : ℝ) t.val,(u (cl s))^2*V ω (cl s)
    MemLp A 2 μ ∧
      (∫ ω, (A ω)^2 ∂μ) ≤ v₂^2*(∫ s in Ioc (0 : ℝ) t.val,(u (cl s))^2)^2 := by
  intro cl A
  let e := fun s => u (cl s)
  let w := fun (ω : Ω) s => V ω (cl s)
  let ν := volume.restrict (Ioc (0 : ℝ) t.val)
  let E := ∫ s, (e s)^2 ∂ν
  let P := fun ω => ∫ s, (e s*w ω s)^2 ∂ν
  have hE₀ : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have he : Continuous e := u.continuous.comp cl.continuous
  have hw (ω : Ω) : Continuous (w ω) := (V ω).continuous.comp cl.continuous
  have hVa' := hVa.isStronglyProgressive_of_continuous (fun ω => (V ω).continuous)
  have hWm : Measurable (fun z : ℝ × Ω => w z.2 z.1) :=
    d.progressiveRealExtension_measurable hT.le ℱ (fun t ω => V ω t) hVa'
  have hVmw : Measurable (Function.uncurry (fun s ω => (w ω s)^2)) := hWm.pow_const 2
  obtain ⟨hi,hBound⟩ := varianceClock_noiseEnergy_le (μ := μ) (T := t.val) hVmw e he
    (fun s _ => ae_of_all _ (fun ω => sq_nonneg (w ω s)))
    (fun s _ => hV₂ (cl s)) (fun s _ => hMoment (cl s))
  have he' (s : ℝ) (ω : Ω) : Real.sqrt ((w ω s)^2) = w ω s := Real.sqrt_sq (hV₀ _ _)
  have hiP : Integrable (fun z : Ω × ℝ => (e z.2*w z.1 z.2)^2) (μ.prod ν) := by
    simpa only [he',ν] using hi
  have hIntP : Integrable P μ := hiP.integral_prod_left
  have hPBudget : (∫ ω, P ω ∂μ) ≤ v₂^2*E := by
    have hEq := integral_prod _ hiP
    rw [← hEq]
    simpa only [he',E,ν] using hBound
  have hAm : AEStronglyMeasurable A μ := by
    have hm : Measurable (fun z : ℝ × Ω => (e z.1)^2*w z.2 z.1) :=
      ((he.measurable.comp measurable_fst).pow_const 2).mul hWm
    exact (hm.stronglyMeasurable.integral_prod_left' (μ := ν)).aestronglyMeasurable
  have hPI (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun s => (f s)^2) ν :=
    (hf.pow 2).intervalIntegrable 0 t.val |>.1
  have hPoint (ω : Ω) : (A ω)^2 ≤ E*P ω := by
    have he₁ : MemLp (fun s => |e s|) 2 ν :=
      (memLp_two_iff_integrable_sq he.abs.aestronglyMeasurable).mpr (by simp only [sq_abs]; exact hPI e he)
    have he₂ : MemLp (fun s => |e s*w ω s|) 2 ν :=
      (memLp_two_iff_integrable_sq (he.mul (hw ω)).abs.aestronglyMeasurable).mpr
        (by simp only [sq_abs]; exact hPI _ (he.mul (hw ω)))
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all ν (fun s => abs_nonneg (e s))) (ae_of_all ν (fun s => abs_nonneg (e s*w ω s)))
      (by simpa using he₁) (by simpa using he₂)
    have hAeq : (∫ s, |e s| * |e s*w ω s| ∂ν) = A ω := by
      change _ = ∫ s, (e s)^2*w ω s ∂ν
      exact integral_congr_ae (ae_of_all _ (fun s => by
        change |e s| * |e s*w ω s| = (e s)^2*w ω s
        rw [abs_mul,abs_of_nonneg (hV₀ ω (cl s)),← mul_assoc,← sq,sq_abs]))
    have hA₀ : 0 ≤ A ω := integral_nonneg (fun s => mul_nonneg (sq_nonneg _) (hV₀ ω (cl s)))
    have hP₀ : 0 ≤ P ω := integral_nonneg (fun _ => sq_nonneg _)
    have hh : A ω ≤ Real.sqrt E*Real.sqrt (P ω) := by
      simpa only [hAeq,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow,E,P] using hCS
    have hh₂ := pow_le_pow_left₀ hA₀ hh 2
    rwa [mul_pow,Real.sq_sqrt hE₀,Real.sq_sqrt hP₀] at hh₂
  have hA₂ : Integrable (fun ω => (A ω)^2) μ := by
    refine (hIntP.const_mul E).mono' (hAm.pow 2) (ae_of_all _ (fun ω => ?_))
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint ω
  refine ⟨(memLp_two_iff_integrable_sq hAm).mpr hA₂,?_⟩
  change (∫ ω, (A ω)^2 ∂μ) ≤ v₂^2*E^2
  calc
    _ ≤ ∫ ω,E*P ω ∂μ := integral_mono hA₂ (hIntP.const_mul E) hPoint
    _ = E*(∫ ω,P ω ∂μ) := integral_const_mul _ _
    _ ≤ E*(v₂^2*E) := mul_le_mul_of_nonneg_left hPBudget hE₀
    _ = _ := by ring

/-- The common-factor Itô noise has a fourth-moment supremum bound
depending only on the uniform factor second moment and the square
energy of the height difference. -/
theorem varianceClock_Ito_noise_difference_fourth_maximal
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) {v₂ : ℝ}
    (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hMoment : ∀ t, (∫ ω, (V ω t)^2 ∂μ) ≤ v₂^2)
    (J K : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJM : Martingale (fun t ω => J ω t) ℱ μ) (hKM : Martingale (fun t ω => K ω t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => K ω t)) :
    let E := ∫ s in Ioc (0 : ℝ) d.T,
      (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2
    Integrable (fun ω => ‖J ω-K ω‖^4) μ ∧
      (∫ ω, ‖J ω-K ω‖^4 ∂μ) ≤ 576*v₂^2*E^2 := by
  intro E
  let tT : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let cl := scalarTimeClamp d.T hT.le
  let U : Ω → C(Icc (0 : ℝ) d.T, ℝ) := fun ω => (u-v)*
    ⟨fun t => Real.sqrt (V ω t),Real.continuous_sqrt.comp (V ω).continuous⟩
  let M := fun ω => J ω-K ω
  have hU (t : Icc (0 : ℝ) d.T) (ω : Ω) : U ω t = (u t-v t)*Real.sqrt (V ω t) := rfl
  have hUa : StronglyAdapted ℱ (fun t ω => U ω t) := by
    intro t
    change StronglyMeasurable[ℱ t] (fun ω => (u t-v t)*Real.sqrt (V ω t))
    exact stronglyMeasurable_const.mul (Real.continuous_sqrt.comp_stronglyMeasurable (hVa t))
  have hMM : Martingale (fun t ω => M ω t) ℱ μ := hJM.sub hKM
  have hMI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r ω => U ω (cl r)) (fun t ω => M ω t) := by
    have hF : (fun r ω => d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t)) r ω -
        d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t)) r ω) =
        fun r ω => U ω (cl r) := by
      funext r ω
      change u (cl r)*Real.sqrt (V ω (cl r))-v (cl r)*Real.sqrt (V ω (cl r)) = _
      rw [hU,sub_mul]
    have h := hJ.sub hK hW₂
    rw [hF] at h
    exact h
  obtain ⟨_,hQ,_⟩ := hMI.actual_square_compensator (hT := hT) hMM.stronglyAdapted hW hWsq hW₂
  rw [hc] at hQ
  have hU₂ (s : ℝ) (ω : Ω) : (U ω (cl s))^2 = ((u-v) (cl s))^2*V ω (cl s) := by
    rw [hU,mul_pow,Real.sq_sqrt (hV₀ _ _)]
    rfl
  obtain ⟨hC,hB⟩ := varianceClock_quadraticClock_second_moment hT μ ℱ (u-v) V hVa hV₀ hV₂ hMoment tT
  have hClock : MemLp (fun ω => ∫ r in Ioc (0 : ℝ) d.T,(U ω (cl r))^2) 2 μ := by
    simpa only [hU₂,cl,tT] using hC
  obtain ⟨hI,hF⟩ := d.continuous_martingale_fourth_maximal_le_clock_second hT μ ℱ hc M U hMM hUa
    (hMI.ae_eq_zero_initial (hT := hT) hW hWsq hW₂) hMI.integrand_memLp hQ hClock
  refine ⟨hI,hF.trans ?_⟩
  have hE : (∫ ω,(∫ r in Ioc (0 : ℝ) d.T,(U ω (cl r))^2)^2 ∂μ) ≤ v₂^2*E^2 := by
    simpa only [hU₂,E,tT,cl,ContinuousMap.sub_apply] using hB
  exact (mul_le_mul_of_nonneg_left hE (by norm_num)).trans_eq (by ring)

/-- The square root of the quadratic occupation costs the calendar L²
size of the direction in the physical L⁴ norm. -/
theorem varianceClock_sqrt_quadraticOccupation_L4
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → ℝ}
    {v κ : ℝ} (hv : 0 ≤ v) (hκ : 0 ≤ κ) (hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω)
    (hA : MemLp A 2 μ) (hB : (∫ ω,(A ω)^2 ∂μ) ≤ v^2*κ^4) :
    let Q := fun ω => Real.sqrt (A ω)
    MemLp Q 4 μ ∧ lpNorm Q 4 μ ≤ Real.sqrt v*κ := by
  intro Q
  have hM : AEStronglyMeasurable Q μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable
  have hEq : (fun ω => ‖Q ω‖^4) =ᵐ[μ] fun ω => (A ω)^2 := by
    filter_upwards [hA₀] with ω h
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),show (4 : ℕ) = 2*2 by decide,pow_mul]
    exact congrArg (fun a : ℝ => a^2) (Real.sq_sqrt h)
  have hI : Integrable (fun ω => ‖Q ω‖^4) μ :=
    ((memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mp hA).congr hEq.symm
  have hQ : MemLp Q 4 μ := (integrable_norm_rpow_iff hM (by norm_num) (by norm_num)).mp (by
    rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num]
    simpa only [Real.rpow_natCast] using hI)
  refine ⟨hQ,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hM]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
  rw [integral_congr_ae hEq]
  have hProd : 0 ≤ Real.sqrt v*κ := mul_nonneg (Real.sqrt_nonneg _) hκ
  have hPower : v^2*κ^4 = (Real.sqrt v*κ)^4 := by
    rw [mul_pow,show (Real.sqrt v)^4 = v^2 by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hv] ]
  rw [hPower] at hB
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) hB (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul hProd]
  norm_num

/-- The quadratic-occupation bound for the actual Itô shock gives a
supremum L⁴ bound on any cell after recentering. -/
theorem varianceClock_Ito_noise_difference_recentered_L4
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) {v₂ : ℝ}
    (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hMoment : ∀ t, (∫ ω, (V ω t)^2 ∂μ) ≤ v₂^2)
    (J K : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hJm : Measurable J) (hKm : Measurable K)
    (hJM : Martingale (fun t ω => J ω t) ℱ μ) (hKM : Martingale (fun t ω => K ω t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => K ω t))
    (a : Icc (0 : ℝ) d.T) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let D := fun ω => ‖(J ω-K ω)-ContinuousMap.const I (J ω a-K ω a)‖
    MemLp D 4 μ ∧ lpNorm D 4 μ ≤ 2*Real.sqrt (Real.sqrt (576*v₂^2))*
      Real.sqrt (∫ s in (0 : ℝ)..d.T,(u (cl s)-v (cl s))^2) := by
  intro I cl D
  let E := ∫ s in Ioc (0 : ℝ) d.T,(u (cl s)-v (cl s))^2
  let F := fun ω => J ω-K ω
  let N := fun ω => ‖F ω‖
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨hNI,hNB⟩ := varianceClock_Ito_noise_difference_fourth_maximal hT μ ℱ hc W hW hWsq hW₂
    u v V hVa hV₀ hV₂ hMoment J K hJM hKM hJ hK
  have hNm : AEStronglyMeasurable N μ := (hJm.sub hKm).norm.aestronglyMeasurable
  have hN : MemLp N 4 μ := (integrable_norm_rpow_iff hNm (by norm_num) (by norm_num)).mp (by
    have hNN (ω : Ω) : ‖N ω‖ = N ω := Real.norm_of_nonneg (norm_nonneg _)
    simpa only [hNN,ENNReal.toReal_ofNat,Real.rpow_ofNat,N,F] using hNI)
  have hLp : lpNorm N 4 μ ≤ Real.sqrt (Real.sqrt (576*v₂^2))*Real.sqrt E := by
    have hEq : lpNorm N 4 μ = Real.sqrt (Real.sqrt (∫ ω,(N ω)^4 ∂μ)) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hNm]
      have hNN (ω : Ω) : ‖N ω‖ = N ω := Real.norm_of_nonneg (norm_nonneg _)
      simp only [hNN,ENNReal.toReal_ofNat,Real.rpow_ofNat]
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (integral_nonneg (fun _ => by positivity))]
      norm_num
    rw [hEq]
    calc
      _ ≤ Real.sqrt (Real.sqrt ((576*v₂^2)*E^2)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hNB)
      _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 576*v₂^2),Real.sqrt_sq hE,
                       Real.sqrt_mul (Real.sqrt_nonneg _)]
  obtain ⟨hDLp,hDSize⟩ := lpNorm_varianceClock_recentered_path_le F (hJm.sub hKm) hN a
  rw [intervalIntegral.integral_of_le hT.le]
  change MemLp D 4 μ ∧ lpNorm D 4 μ ≤ 2*Real.sqrt (Real.sqrt (576*v₂^2))*Real.sqrt E
  exact ⟨hDLp,hDSize.trans ((mul_le_mul_of_nonneg_left hLp (by norm_num)).trans_eq (by ring))⟩

/-- Weighted occupation on any fixing cell is controlled by the
calendar energy of the shock and the uniform second moment of the factor. -/
theorem varianceClock_quadratic_occupation_cell_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {c d : ℝ} (hcd : c ≤ d) (k : ℝ → ℝ) (hk : Continuous k)
    (V : ℝ → Ω → ℝ) (hV : Measurable (Function.uncurry V)) (hV₀ : ∀ t w, 0 ≤ V t w)
    {m v : ℝ} (hMean : ∀ t ∈ Ioc c d, Integrable (V t) μ ∧ (∫ w,V t w ∂μ) ≤ m)
    (hSlice : ∀ t ∈ Ioc c d, Integrable (fun w => (V t w)^2) μ ∧ (∫ w,(V t w)^2 ∂μ) ≤ v^2) :
    let κ := Real.sqrt (∫ r in c..d,(k r)^2)
    let A := fun w => ∫ r in c..d,(k r)^2*V r w
    MemLp A 2 μ ∧ (∫ w,(A w)^2 ∂μ) ≤ v^2*κ^4 := by
  intro κ A
  let ν := volume.restrict (Ioc c d)
  let w := fun r => (k r)^2
  have hWeight : Integrable w ν := (hk.pow 2).integrableOn_Ioc
  have hA : Measurable A := by
    simp_rw [A,intervalIntegral.integral_of_le hcd]
    have hm : Measurable (fun z : ℝ × Ω => (k z.1)^2*V z.1 z.2) :=
      ((hk.measurable.comp measurable_fst).pow_const 2).mul hV
    exact (hm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hI : ∀ᵐ t ∂ν, Integrable (V t) μ ∧ (∫ x,V t x ∂μ) ≤ m :=
    (ae_restrict_mem measurableSet_Ioc).mono hMean
  have hM : ∀ᵐ t ∂ν, Integrable (fun x => (V t x)^(2 : ℝ)) μ ∧
      (∫ x,(V t x)^(2 : ℝ) ∂μ) ≤ v^2 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => by simpa only [Real.rpow_two] using hSlice t ht)
  have h := DufetelleMath.Probability.integral_rpow_weighted_occupation_le μ ν w (hk.pow 2).measurable
    hWeight (fun _ => sq_nonneg _) V hV hV₀ (by norm_num : (1 : ℝ) ≤ 2) hI hM
  have hE : 0 ≤ ∫ r in c..d,(k r)^2 := intervalIntegral.integral_nonneg_of_forall hcd (fun _ => sq_nonneg _)
  have hκ : κ^4 = (∫ r in c..d,(k r)^2)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hE]
  have h' : Integrable (fun x => (A x)^2) μ ∧ (∫ x,(A x)^2 ∂μ) ≤ (∫ r in c..d,(k r)^2)^2*v^2 := by
    simpa only [A,w,ν,Real.rpow_two,intervalIntegral.integral_of_le hcd] using h
  exact ⟨(memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr h'.1,
    h'.2.trans_eq (by rw [hκ,mul_comm])⟩

end DufetelleMath.MathematicalFinance
