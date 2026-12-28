/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.DoobL2Continuous
import LSV.StrongExistence.ScalarStoppedItoData
import LSV.StrongExistence.AdaptedPlanarExit
import LSV.StrongExistence.SmallerStopIntegral
import LSV.LocalizedContinuousMartingaleStopping

/-! Fourth-moment supremum bounds from a scalar martingale's quadratic clock. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LSV

/-- A bounded scalar semimartingale has the exact tested generator
identity in expectation. Apply the smoothed maximum identity to
the same process in both coordinates. -/
theorem BoundedScalarItoData.expected_test
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (X : BoundedScalarItoData μ ℱ R L)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    let x := fun w : Ω × ℝ => X.state (scalarTimeClamp T hT w.2) w.1
    (∫ ξ, f (X.state t ξ) ∂μ) - (∫ ξ, f (X.state s ξ) ∂μ) =
      ∫ w : Ω × ℝ, deriv f (x w)*X.drift w.2 w.1+
        deriv (deriv f) (x w)/2*(X.diff w.2 w.1)^2 ∂μ.prod (volume.restrict (Ioc s.val t.val)) := by
  intro x
  have hCross : Martingale (fun t ξ => X.mart t ξ*X.mart t ξ -
    ∫ r in Ioc 0 t.val,X.diff r ξ*X.diff r ξ) ℱ μ := by
    simpa only [pow_two] using X.compensator
  have h := smoothScalarMaximum_expected_ito_bounded_pair hT μ ℱ R L hR hL X X hCross
    s t hst 1 zero_lt_one f hf
  have hDiag (y : ℝ) : smoothScalarMaximum 1 y y = y := by
    simp [smoothScalarMaximum,smoothAbsolute]
  dsimp only at h
  simp only [hDiag,sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,zero_div,add_zero] at h
  rw [h]
  apply integral_congr_ae
  refine ae_of_all _ (fun w => ?_)
  dsimp only [x]
  ring

/-- On a bounded stop, the fourth power of the martingale supremum is
controlled by the second moment of its actual quadratic clock. -/
theorem BoundedScalarItoData.fourth_maximal_le_clock_second
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (X : BoundedScalarItoData μ ℱ R L) (M : Ω → C(Icc (0 : ℝ) T, ℝ))
    (hMm : Measurable M) (hX : X.state = fun t ξ => M ξ t) (hM : X.mart = X.state)
    (hB : X.drift = 0) (h₀ : ∀ᵐ ξ ∂μ, M ξ ⟨0,le_rfl,hT⟩ = 0)
    (grid : ℕ → ℕ → Icc (0 : ℝ) T) (N : ℕ → ℕ)
    (hGrid : ∀ n, Monotone (grid n)) (hEnd : ∀ n, grid n (N n) = ⟨T,hT,le_rfl⟩)
    (hApprox : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n ≤ N n) ∧
      Tendsto (fun n => grid n (k n)) atTop (𝓝 t))
    (hClock : MemLp (fun ξ => ∫ r in Ioc (0 : ℝ) T,(X.diff r ξ)^2) 2 μ) :
    Integrable (fun ξ => ‖M ξ‖^4) μ ∧
      (∫ ξ, ‖M ξ‖^4 ∂μ) ≤ 576 * ∫ ξ, (∫ r in Ioc (0 : ℝ) T,(X.diff r ξ)^2)^2 ∂μ := by
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let tT : Icc (0 : ℝ) T := ⟨T,hT,le_rfl⟩
  let : Nonempty (Icc (0 : ℝ) T) := ⟨t₀⟩
  let ν := μ.prod (volume.restrict (Ioc (0 : ℝ) T))
  have hMart : Martingale (fun t ξ => M ξ t) ℱ μ := by
    rw [← hX,← hM]
    exact X.is_mart
  have hState (t : Icc (0 : ℝ) T) (ξ : Ω) : X.state t ξ = M ξ t := congrFun (congrFun hX t) ξ
  have hMT : MemLp (fun ξ => M ξ tT) 4 μ :=
    MemLp.of_bound ((hMart.stronglyAdapted tT).mono (ℱ.le tT)).aestronglyMeasurable R
      (X.bound.mono (fun ξ h => by
        simpa only [Real.norm_eq_abs,hState] using (h tT).1))
  obtain ⟨hSup,hDoob⟩ := continuous_martingale_fourth_maximal_of_terminal_memLp μ ℱ M hMm
    hMart tT (fun t => t.2.2) hMT grid N hGrid hEnd hApprox
  let E := ∫ ξ,(M ξ tT)^4 ∂μ
  let S := ∫ ξ,‖M ξ‖^4 ∂μ
  let A := fun ξ => ∫ r in Ioc (0 : ℝ) T,(X.diff r ξ)^2
  let A₂ := ∫ ξ,(A ξ)^2 ∂μ
  have hA₀ (ξ : Ω) : 0 ≤ A ξ := integral_nonneg (fun _ => sq_nonneg _)
  have hE₀ : 0 ≤ E := integral_nonneg (fun _ => by positivity)
  have hS₀ : 0 ≤ S := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  have hA₂₀ : 0 ≤ A₂ := integral_nonneg (fun _ => sq_nonneg _)
  have h1 (x : ℝ) : deriv (fun y : ℝ => y^4) x = 4*x^3 := by
    have hh := ((hasDerivAt_id x).pow 4).deriv
    change deriv (fun y : ℝ => y^4) x = ((4 : ℕ) : ℝ)*x^(4-1)*1 at hh
    exact hh.trans (by norm_num)
  have h2 (x : ℝ) : deriv (deriv (fun y : ℝ => y^4)) x = 12*x^2 := by
    rw [show deriv (fun y : ℝ => y^4) = (fun x => 4*x^3) from funext h1]
    have hh := (((hasDerivAt_id x).pow 3).const_mul (4 : ℝ)).deriv
    change deriv (fun y : ℝ => 4*y^3) x = 4*(((3 : ℕ) : ℝ)*x^(3-1)*1) at hh
    exact hh.trans (by norm_num; ring)
  have hTest := X.expected_test hT μ ℱ hR hL t₀ tT tT.2.1 (fun x => x^4) (contDiff_id.pow 4)
  have hBase : (∫ ξ,(M ξ t₀)^4 ∂μ) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h₀.mono (fun ξ h => by simp [t₀,h]))]
    exact integral_zero _ _
  let q := fun w : Ω × ℝ => (X.diff w.2 w.1)^2
  let f := fun w : Ω × ℝ => (M w.1 (scalarTimeClamp T hT w.2))^2*q w
  have hEeq : E = 6*(∫ w,f w ∂ν) := by
    dsimp only at hTest
    rw [hX] at hTest
    change (∫ ξ,(M ξ tT)^4 ∂μ)-(∫ ξ,(M ξ t₀)^4 ∂μ) = _ at hTest
    rw [hBase,sub_zero] at hTest
    change (∫ ξ,(M ξ tT)^4 ∂μ) = _
    rw [hTest,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ (fun w => ?_)
    simp only [hB,Pi.zero_apply,mul_zero,zero_add,h2,f,q]
    ring
  have hFi : Integrable f ν := by
    have hg : Measurable (fun w : Ω × ℝ => (M w.1 (scalarTimeClamp T hT w.2))^2) := by
      have h := X.measurable_state.pow_const 2
      rw [hX] at h
      exact h.comp (((scalarTimeClamp T hT).continuous.measurable.comp measurable_snd).prodMk measurable_fst)
    have hbLocal : ∀ᵐ w : Ω × ℝ ∂ν, ∀ t, |M w.1 t| ≤ R :=
      Measure.quasiMeasurePreserving_fst.ae (X.bound.mono (fun ξ h t => by
        simpa only [hState] using (h t).1))
    refine X.square_diff.integrable_sq.bdd_mul hg.aestronglyMeasurable (c := R^2) ?_
    filter_upwards [hbLocal] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (M w.1 (scalarTimeClamp T hT w.2))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw _) _
  have hS₂ : MemLp (fun ξ => ‖M ξ‖^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hMm.norm.pow_const 2).aestronglyMeasurable).mpr
      (by simpa only [← pow_mul] using hSup)
  have hFA : (∫ w,f w ∂ν) ≤ ∫ ξ, ‖M ξ‖^2*A ξ ∂μ := by
    rw [integral_prod _ hFi]
    apply integral_mono_ae hFi.integral_prod_left (hS₂.integrable_mul hClock)
    filter_upwards [hFi.prod_right_ae,X.square_diff.integrable_sq.prod_right_ae] with ξ hf hq
    change (∫ r in Ioc (0 : ℝ) T,f (ξ,r)) ≤ ‖M ξ‖^2*(∫ r in Ioc 0 T,(X.diff r ξ)^2)
    rw [← integral_const_mul]
    apply integral_mono hf (hq.const_mul (‖M ξ‖^2))
    intro r
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs (M ξ (scalarTimeClamp T hT r))]
    exact pow_le_pow_left₀ (abs_nonneg _) ((M ξ).norm_coe_le_norm _) _
  have hCS : (∫ ξ, ‖M ξ‖^2*A ξ ∂μ) ≤ Real.sqrt S*Real.sqrt A₂ := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all μ (fun ξ => sq_nonneg ‖M ξ‖)) (ae_of_all _ hA₀)
      (by simpa using hS₂) (by simpa using hClock)
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow,← pow_mul,S,A₂] using h
  have hFourth : E ≤ 144*A₂ := by
    by_cases hE : E = 0
    · rw [hE]; positivity
    have hPos : 0 < Real.sqrt E := Real.sqrt_pos.mpr (lt_of_le_of_ne hE₀ (Ne.symm hE))
    have h := calc
      E = 6*(∫ w,f w ∂ν) := hEeq
      _ ≤ 6*(∫ ξ, ‖M ξ‖^2*A ξ ∂μ) := mul_le_mul_of_nonneg_left hFA (by norm_num)
      _ ≤ 6*(Real.sqrt S*Real.sqrt A₂) := mul_le_mul_of_nonneg_left hCS (by norm_num)
      _ ≤ 6*(Real.sqrt (4*E)*Real.sqrt A₂) := by gcongr
      _ = Real.sqrt E*(12*Real.sqrt A₂) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
        ring
    have hRoot : Real.sqrt E ≤ 12*Real.sqrt A₂ := by
      apply le_of_mul_le_mul_left _ hPos
      rw [← sq,Real.sq_sqrt hE₀]
      exact h
    have hSqr := pow_le_pow_left₀ (Real.sqrt_nonneg E) hRoot 2
    rw [Real.sq_sqrt hE₀,mul_pow,Real.sq_sqrt hA₂₀] at hSqr
    norm_num at hSqr ⊢
    exact hSqr
  refine ⟨hSup,?_⟩
  calc
    _ ≤ 4*E := hDoob
    _ ≤ 4*(144*A₂) := mul_le_mul_of_nonneg_left hFourth (by norm_num)
    _ = _ := by dsimp only [A₂,A]; ring

namespace OriginalLSVCoefficientValues

/-- Stop the martingale together with its continuous integrand and
pass the bounded fourth-moment estimate through the exhaustion.
The clock, rather than a bound on its density, controls the result. -/
theorem continuous_martingale_fourth_maximal_le_clock_second
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (M U : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hM : Martingale (fun t ξ => M ξ t) ℱ μ)
    (hU : StronglyAdapted ℱ (fun t ξ => U ξ t))
    (h₀ : ∀ᵐ ξ ∂μ, M ξ ⟨0,le_rfl,hT.le⟩ = 0)
    (hD : MemLp (fun z : Ω × ℝ => U z.1 (scalarTimeClamp d.T hT.le z.2)) 2
      (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hQ : Martingale (fun t ξ => (M ξ t)^2-
      ∫ r in Ioc 0 t.val,(U ξ (scalarTimeClamp d.T hT.le r))^2) ℱ μ)
    (hClock : MemLp (fun ξ => ∫ r in Ioc (0 : ℝ) d.T,(U ξ (scalarTimeClamp d.T hT.le r))^2) 2 μ) :
    Integrable (fun ξ => ‖M ξ‖^4) μ ∧
      (∫ ξ, ‖M ξ‖^4 ∂μ) ≤
        576*(∫ ξ,(∫ r in Ioc 0 d.T,(U ξ (scalarTimeClamp d.T hT.le r))^2)^2 ∂μ) := by
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let tT : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let ν := μ.prod (volume.restrict (Ioc (0 : ℝ) d.T))
  let F := fun r ξ => U ξ (scalarTimeClamp d.T hT.le r)
  let A := fun ξ => ∫ r in Ioc (0 : ℝ) d.T,(F r ξ)^2
  let Y : Ω → VectorPath d.T := fun ξ => (M ξ).prodMk (U ξ)
  let R := fun n : ℕ => (n : ℝ)+1
  let τ (n : ℕ) (ξ : Ω) := planarPathExit d.T hT.le (R n) (Y ξ)
  let P (n : ℕ) (ξ : Ω) := scalarStoppedPath (τ n ξ) (M ξ)
  have hR (n : ℕ) : 0 ≤ R n := by dsimp only [R]; positivity
  have hMm : Measurable M := ContinuousMap.measurable_iff_eval.mpr
    (fun t => ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have hτ (n : ℕ) : IsStoppingTime ℱ (fun ξ => (τ n ξ : WithTop (Icc (0 : ℝ) d.T))) :=
    planarPathExit_adapted ℱ Y (fun t => (hM.stronglyAdapted t).prodMk (hU t)) (R n)
  have hF : Measurable (Function.uncurry F) := d.progressiveRealExtension_measurable hT.le ℱ _
    (hU.isStronglyProgressive_of_continuous (fun ξ => (U ξ).continuous))
  have hBound (n : ℕ) : Integrable (fun ξ => ‖P n ξ‖^4) μ ∧
      (∫ ξ, ‖P n ξ‖^4 ∂μ) ≤ 576*(∫ ξ,(A ξ)^2 ∂μ) := by
    let σ := τ n
    let D := d.stoppedBracketDensity F σ
    let Aσ := fun ξ => ∫ r in Ioc (0 : ℝ) d.T,(D r ξ)^2
    have hPm : Measurable (P n) := ContinuousMap.measurable_iff_eval.mpr (fun s =>
      continuous_eval.measurable.comp (hMm.prodMk
        (measurable_const.min (d.finite_stoppingTime_measurable ℱ σ (hτ n)))))
    have hPM := d.continuous_martingale_stopped hT μ ℱ (fun t ξ => M ξ t)
      hM (fun ξ => (M ξ).continuous) σ (hτ n)
    have hMD := d.continuous_cross_compensator_smaller_stop hT μ ℱ hc
      (fun t ξ => M ξ t) (fun t ξ => M ξ t) (fun r ξ => (F r ξ)^2)
      hM.stronglyAdapted hM.stronglyAdapted (fun ξ => (M ξ).continuous) (fun ξ => (M ξ).continuous)
      (hF.pow_const 2) hD.integrable_sq.prod_right_ae (fun _ => tT) σ (hτ n) (fun ξ => (σ ξ).2.2)
      (by
        convert hQ using 1
        funext t ξ
        have he : min t tT = t := min_eq_left t.2.2
        simp only [he,bracketDensityPrimitive,pow_two]
        rfl)
    have hStop (r : ℝ) (ξ : Ω) : d.stoppedBracketDensity (fun v η => (F v η)^2) σ r ξ = (D r ξ)^2 := by
      by_cases h : r ∈ Iic (σ ξ).val <;> simp [D,stoppedBracketDensity,h]
    have hPD : Martingale (fun t ξ => (P n ξ t)^2-∫ r in Ioc 0 t.val,(D r ξ)^2) ℱ μ := by
      change Martingale (fun t ξ => M ξ (min t (σ ξ))*M ξ (min t (σ ξ)) -
        ∫ r in Ioc 0 t.val,d.stoppedBracketDensity (fun s η => (F s η)^2) σ r ξ) ℱ μ at hMD
      simp only [hStop] at hMD
      simpa only [P,scalarStoppedPath_apply,pow_two] using hMD
    have hb : ∀ᵐ ξ ∂μ, ∀ t, |M ξ (min t (σ ξ))| ≤ R n := by
      filter_upwards [h₀] with ξ hξ t
      by_cases ht : ‖Y ξ t₀‖ < R n
      · exact (norm_fst_le _).trans (planarPathExit_stopped_norm_le d.T hT.le (R n) (Y ξ) ht t)
      · have hσ₀ : σ ξ = t₀ :=
          planarPathExit_zero_of_initial_ge d.T hT.le (R n) (Y ξ) (le_of_not_gt ht)
        have ht₀ : t₀ ≤ t := t.2.1
        rw [hσ₀,min_eq_right ht₀]
        simpa only [t₀,hξ,abs_zero] using hR n
    have hD_bound : ∀ᵐ w : Ω × ℝ ∂ν, |D w.2 w.1| ≤ R n := by
      have hTime : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc (0 : ℝ) d.T :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hTime] with w hw
      by_cases hs : w.2 ∈ Iic (σ w.1).val
      · have h := norm_le_of_positive_time_before_planar_exit hT.le ⟨hw.1.le,hw.2⟩ hw.1 (Y w.1) hs
        have hf : |F w.2 w.1| ≤ R n := (norm_snd_le _).trans h
        simpa only [D,stoppedBracketDensity,indicator_of_mem hs] using hf
      · simpa only [D,stoppedBracketDensity,indicator_of_notMem hs,abs_zero] using hR n
    have hDm : Measurable (fun w : ℝ × Ω => D w.1 w.2) :=
      d.stoppedBracketDensity_measurable F hF σ (d.finite_stoppingTime_measurable ℱ σ (hτ n))
    have hDm' : Measurable (fun w : Ω × ℝ => D w.2 w.1) := by
      change Measurable ((fun w : ℝ × Ω => D w.1 w.2) ∘ (Prod.swap : Ω × ℝ → ℝ × Ω))
      exact hDm.comp measurable_swap
    have hD_le (r : ℝ) (ξ : Ω) : (D r ξ)^2 ≤ (F r ξ)^2 := by
      by_cases h : r ∈ Iic (σ ξ).val
      · simp [D,stoppedBracketDensity,h]
      · simpa [D,stoppedBracketDensity,h] using sq_nonneg (F r ξ)
    have hDInt : Integrable (fun w : Ω × ℝ => (D w.2 w.1)^2) ν := by
      apply hD.integrable_sq.mono' (hDm'.pow_const 2).aestronglyMeasurable
      exact ae_of_all _ (fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD_le _ _)
    have hA_le : ∀ᵐ ξ ∂μ, Aσ ξ ≤ A ξ := by
      filter_upwards [hDInt.prod_right_ae,hD.integrable_sq.prod_right_ae] with ξ hI hF
      exact integral_mono hI hF (fun r => hD_le r ξ)
    have hA₀ (ξ : Ω) : 0 ≤ Aσ ξ := integral_nonneg (fun _ => sq_nonneg _)
    have hAm : AEStronglyMeasurable Aσ μ := hDInt.integral_prod_left.aestronglyMeasurable
    have hA₂ : MemLp Aσ 2 μ :=
      (show MemLp A 2 μ from hClock).mono' hAm
        (hA_le.mono (fun ξ h => (Real.norm_of_nonneg (hA₀ ξ)).trans_le h))
    have hEq : ∀ᵐ ξ ∂μ, ∀ t, M ξ (min t (σ ξ)) = M ξ t₀+P n ξ t+∫ r in Ioc 0 t.val,(0 : ℝ) := by
      filter_upwards [h₀] with ξ h t
      change M ξ (min t (σ ξ)) = M ξ t₀+M ξ (min t (σ ξ))+_
      rw [show M ξ t₀ = 0 from h]
      simp
    obtain ⟨Q,hQS,hQM,hQB,hQD⟩ := exists_stopped_expected_ito_data (hT := hT) M
      hM.stronglyAdapted σ (hτ n) (fun t ξ => P n ξ t) hPM
      (ae_of_all _ (fun ξ => (P n ξ).continuous)) (fun _ _ => (0 : ℝ)) D
      measurable_const hDm' hPD hEq
      (R n) 0 (R n) (hR n) le_rfl hb (hD_bound.mono (fun _ h => ⟨by simp,h⟩))
    have hQS' : Q.state = fun t ξ => P n ξ t := hQS
    obtain ⟨hi,hBound⟩ := Q.fourth_maximal_le_clock_second hT.le μ ℱ (by positivity)
      le_rfl (P n) hPm hQS' (hQM.trans hQS'.symm) hQB
      (h₀.mono (fun ξ h => by
        have hmin : min t₀ (σ ξ) = t₀ := min_eq_left (σ ξ).2.1
        change M ξ (min t₀ (σ ξ)) = 0
        rw [hmin]
        exact h))
      (d.scalarNormalizationGrid hT.le) (fun n => n+1) (d.scalarNormalizationGrid_monotone hT)
      (d.scalarNormalizationGrid_end hT) (d.scalarNormalizationGrid_approximates hT)
      (by simpa only [hQD] using hA₂)
    refine ⟨hi,hBound.trans ?_⟩
    simp only [hQD]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae hA₂.integrable_sq hClock.integrable_sq ?_)
      (by norm_num)
    exact hA_le.mono (fun ξ h => pow_le_pow_left₀ (hA₀ ξ) h _)
  refine nonnegative_integral_budget_of_ae_tendsto μ (fun n ξ => ‖P n ξ‖^4)
    (fun ξ => ‖M ξ‖^4) _ (by positivity) (fun n => (hBound n).1)
    (fun _ _ => pow_nonneg (norm_nonneg _) _) (fun n => (hBound n).2)
    (hMm.norm.pow_const 4).aestronglyMeasurable (fun _ => pow_nonneg (norm_nonneg _) _) ?_
  apply ae_of_all _
  intro ξ
  obtain ⟨n,hn⟩ := energyLevelStop_exhausts
    (fun t ξ => ‖planarStoppedPath t (Y ξ)‖) (fun ξ => planarStoppedPath_norm_monotone (Y ξ)) ξ
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.2
  refine ⟨n,fun k hk => ?_⟩
  have hτT : τ k ξ = tT := hn k hk
  have hSame : P k ξ = M ξ := by
    ext t
    change M ξ (min t (τ k ξ)) = _
    have ht : t ≤ tT := t.2.2
    rw [hτT,min_eq_left ht]
  change ‖M ξ‖^4 = ‖P k ξ‖^4
  rw [hSame]

end OriginalLSVCoefficientValues
end LSV
