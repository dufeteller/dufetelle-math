/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ContinuousCurveDifferentiation
import Foundations.MeasureTheory.ExpectedLinearResponse
import DufetelleMath.MathematicalFinance.VarianceClockOccupationUniformBudget
import DufetelleMath.MathematicalFinance.VarianceClockHeightVariation

/-! Fréchet differentiation of occupation curves for a common-driver Lamperti family. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped Interval ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The occupied moment has a Fréchet derivative in the uniform curve
norm on the actual common-driver Lamperti family. -/
theorem exists_varianceClockOccupation_hasFDerivAt_on_admissible
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hCompl : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVm : Measurable V)
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ : ℝ} (hv₄ : 0 ≤ v₄)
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
    {La Ka Ba U Lf Kf Bf : ℝ} (hLa : 0 ≤ La) (hKa : 0 ≤ Ka) (hBa : 0 ≤ Ba)
    (hU : 0 ≤ U) (hLf : 0 ≤ Lf) (hKf : 0 ≤ Kf)
    (hALip : ∀ x y, |a x-a y| ≤ La*|x-y|) (hADLip : ∀ x y, |a' x-a' y| ≤ Ka*|x-y|)
    (hABound : ∀ x, |a x| ≤ Ba) (hFBound : ∀ x, |f x| ≤ Bf) (hDfBound : ∀ x, |f' x| ≤ Lf)
    (hFLip : ∀ x z, |f x-f z| ≤ Lf*|x-z|)
    (hFTaylor : ∀ x z, |f z-f x-f' x*(z-x)| ≤ Kf*(z-x)^2)
    (u : C(Icc (0 : ℝ) d.T, ℝ)) (M : C(Icc (0 : ℝ) d.T, ℝ) → C(Icc (0 : ℝ) d.T, ℝ))
    (admissible : Set C(Icc (0 : ℝ) d.T, ℝ)) (hNear : admissible ∈ 𝓝 u)
    (hBand : ∀ v ∈ admissible, ∀ t, 0 ≤ u t ∧ u t ≤ U ∧ 0 ≤ v t ∧ v t ≤ U)
    (hOcc : ∀ v t, M v t = varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z v ω t) f) :
    let cl := scalarTimeClamp d.T hT.le
    let P := C(Icc (0 : ℝ) d.T, ℝ)
    let C := Ka*U^2+4*La*U+2*Ba
    let N := 2*(Real.sqrt (Real.sqrt (576*v₂^2))+2*U*Ba*v₄*Real.sqrt d.T)
    let K := (Kf*v₂+Lf*C*d.T*v₄^2)*(1+N^2*d.T)
    let Lip := Lf*v₂*N*Real.sqrt d.T
    (∀ v ω t, Z v ω t = z₀ ω+J v ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (cl s))^2*V ω (cl s)*a (Z v ω (cl s))) →
    ∃ R : P → Ω → P, ∃ DM : P →L[ℝ] P,
      (∀ k, Measurable (R k)) ∧ (∀ k t, DM k t = ∫ ω,V ω t*f' (Z u ω t)*R k ω t ∂μ) ∧
      ‖DM‖ ≤ Lip ∧ HasFDerivAt M DM u ∧
      ∀ v ∈ admissible, ‖M v-M u‖ ≤ Lip*‖v-u‖ ∧ ‖M v-M u-DM (v-u)‖ ≤ K*‖v-u‖^2 := by
  intro cl P C N K Lip hEq
  have ha : Continuous a := continuous_iff_continuousAt.mpr (fun s => (hDa s).continuousAt)
  have hNoiseLinear : ∀ k l (c : ℝ), J (k-c • l) =ᵐ[μ] fun ω => J k ω-c • J l ω :=
    varianceClock_Ito_noise_linearCombination_ae hT hW hWsq hW₂ (fun t ω => V ω t) J hJI
  obtain ⟨R,hRm,hREq,hRLinear⟩ := exists_varianceClock_measurable_heightVariation hT.le μ u V (Z u)
    hVm (hZm u) J hJm hNoiseLinear ha ha'
  let H (t : Icc (0 : ℝ) d.T) (k : P) := fun ω => V ω t*f' (Z u ω t)*R k ω t
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hv₂ : 0 ≤ v₂ := (Real.sqrt_nonneg _).trans (hV₂ ⟨0,le_rfl,hT.le⟩).2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hLip₀ : 0 ≤ Lip := by dsimp only [Lip]; positivity
  have hWBound : 0 ≤ Kf*v₂+Lf*C*d.T*v₄^2 := by positivity
  have hK : 0 ≤ K := mul_nonneg hWBound (by positivity)
  have hError (k : P) (hk : u+k ∈ admissible) (t : Icc (0 : ℝ) d.T) :
      Integrable (H t k) μ ∧
        |M (u+k) t-M u t-(∫ ω,H t k ω ∂μ)| ≤ K*‖k‖^2 ∧
        |M (u+k) t-M u t| ≤ Lip*‖k‖ := by
    let v := u+k
    have hInc : v-u = k := by dsimp only [v]; abel
    have hRect : ∀ s, 0 ≤ u s ∧ u s ≤ U ∧ 0 ≤ v s ∧ v s ≤ U := hBand (u+k) hk
    have hMoment₂ (s : Icc (0 : ℝ) d.T) : (∫ ω,(V ω s)^2 ∂μ) ≤ v₂^2 := by
      have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hV₂ s).2 2
      simpa only [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using hp
    obtain ⟨hLp,hNorm,hCouple,hFourthDiff⟩ := varianceClock_heightCoupling_fourth_residual_budget hT μ ℱ hCompl
      W hW hWsq hW₂ u v V hVa hV₀ hv₄ (fun s => (hV₂ s).1.integrable_sq) hMoment₂ hV₄ hFourth
      (J u) (J v) (Z u) (Z v) (hJm u) (hJm v) (hZm u) (hZm v) (hJM u) (hJM v) (hJI u) (hJI v)
      hDa ha' hSign hU hBa hRect hABound z₀ (hEq u) (hEq v)
    let J₀ := fun ω => ContinuousMap.const _ (z₀ ω)+J u ω
    let J₁ := fun ω => ContinuousMap.const _ (z₀ ω)+J v ω
    have hJDiff : J k =ᵐ[μ] fun ω => J v ω-J u ω := by
      simpa only [one_smul,hInc] using hNoiseLinear v u 1
    have hRéponse : ∀ᵐ ω ∂μ, ∀ s, R k ω s = J₁ ω s-J₀ ω s-∫ e in (0 : ℝ)..(s : ℝ),
        (u (cl e))^2*V ω (cl e)*a' (Z u ω (cl e))*R k ω (cl e)+
        2*u (cl e)*(v (cl e)-u (cl e))*V ω (cl e)*a (Z u ω (cl e)) := by
      filter_upwards [hJDiff] with ω hJu s
      have hAt (y : ℝ) : (v (cl y)-u (cl y)) = k (cl y) := by
        change (v-u) (cl y) = k (cl y)
        exact congrArg (fun p : P => p (cl y)) hInc
      have hAt' : J₁ ω s-J₀ ω s = J k ω s := by
        change z₀ ω+J v ω s-(z₀ ω+J u ω s) = J k ω s
        rw [hJu,ContinuousMap.sub_apply]
        ring
      simp_rw [hAt,hAt']
      exact hREq k ω s
    obtain ⟨hHi,hE⟩ := varianceClock_heightOccupation_linearization_error_le hT ℱ u v V (Z u) (Z v)
      (R k) J₀ J₁ hVa hV₀ (hZm u) (hZm v) (hRm k) hDa ha' hSign hf hf'
      hLa hKa hBa hU hLf hKf hALip hADLip hABound hFBound hDfBound hFTaylor hRect
      (fun s => (hV₂ s).1) hV₄ hFourth hCouple t (hEq u) (hEq v) hRéponse
    refine ⟨hHi,?_,?_⟩
    · simp only [hOcc,v] at hE ⊢
      have hW := varianceClock_occupationTaylor_weight_budget hT ℱ V hVa hV₀ hKf hLf hC
        (fun s => (hV₂ s).1) (fun s => (hV₂ s).2) hV₄ hFourth t
      have hD : Real.sqrt (∫ ω,‖Z v ω-Z u ω‖^4 ∂μ) ≤ N^2*d.T*‖k‖^2 := by
        simpa only [N,hInc] using hFourthDiff
      refine hE.trans ((mul_le_mul hW (add_le_add (le_refl _) hD) (by positivity) hWBound).trans_eq ?_)
      simp only [K,add_sub_cancel_left]
      ring
    · rw [hOcc,hOcc]
      have hSup : ∀ᵐ ω ∂μ, ‖Z v ω t-Z u ω t‖ ≤ ‖Z v ω-Z u ω‖ := ae_of_all _ (fun ω =>
        (Z v ω-Z u ω).norm_coe_le_norm t)
      have h := abs_varianceClockOccupation_sub_le_of_path_lpNorm_four μ (hV₂ t).1
        ((ContinuousMap.measurable_eval t).comp (hZm v)) ((ContinuousMap.measurable_eval t).comp (hZm u))
        hLp hSup hLf hf.measurable hFBound hFLip
      have hNorm' : lpNorm (fun ω => ‖Z v ω-Z u ω‖) 4 μ ≤ N*Real.sqrt d.T*‖k‖ := by
        simpa only [N,hInc] using hNorm
      refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hV₂ t).2 hLf) hNorm'
        lpNorm_nonneg (mul_nonneg hLf hv₂)).trans_eq ?_)
      dsimp only [Lip]
      ring
  have hLinear (t : Icc (0 : ℝ) d.T) (k l : P) (c : ℝ) :
      H t (k-c • l) =ᵐ[μ] fun ω => H t k ω-c*H t l ω := by
    filter_upwards [hRLinear k l c] with ω hRω
    dsimp only [H]
    rw [hRω,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hSmall (k : P) (hk : ‖k‖ < r) : u+k ∈ admissible := by
    apply hBall
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hk
  have hExist (t : Icc (0 : ℝ) d.T) := DufetelleMath.MeasureTheory.exists_expectedLinearMap_of_local_integrability
    μ (H t) hr (hLinear t) (fun k hk => (hError k (hSmall k hk) t).1)
  choose D hDint hD using hExist
  have hTaylor (k : P) (hk : u+k ∈ admissible) (t : Icc (0 : ℝ) d.T) :
      |M (u+k) t-M u t-D t k| ≤ K*‖k‖^2 := by rw [hD]; exact (hError k hk t).2.1
  have hNorm (t : Icc (0 : ℝ) d.T) (k : P) : |D t k| ≤ Lip*‖k‖ :=
    Analysis.abs_linearResponse_le_of_quadratic_remainder (fun y => M y t) u (D t) hr
      (fun l hl => (hError l (hSmall l hl) t).2.2) (fun l hl => hTaylor l (hSmall l hl) t) k
  obtain ⟨DM,hApply,hSize,hDeriv,_⟩ := Analysis.exists_hasFDerivAt_continuousMap_of_pointwise_remainder
    M u D hr hK hLip₀ hNorm (fun k hk => hTaylor k (hSmall k hk))
  refine ⟨R,DM,hRm,fun k t => (hApply k t).trans (hD t k),hSize,hDeriv,?_⟩
  intro v hv
  have he : u+(v-u) = v := by abel
  have hEv (t : Icc (0 : ℝ) d.T) := hError (v-u) (he.symm ▸ hv) t
  refine ⟨(ContinuousMap.norm_le _ (mul_nonneg hLip₀ (norm_nonneg _))).mpr (fun t => ?_),
    (ContinuousMap.norm_le _ (mul_nonneg hK (sq_nonneg _))).mpr (fun t => ?_)⟩
  · change |M v t-M u t| ≤ _
    simpa only [he] using (hEv t).2.2
  · change |M v t-M u t-DM (v-u) t| ≤ _
    simpa only [he,hApply,hD] using (hEv t).2.1

/-- The occupied moment has a Fréchet derivative in the uniform curve
norm on the actual common-driver Lamperti family. -/
theorem exists_varianceClockOccupation_hasFDerivAt
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hCompl : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVm : Measurable V)
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ : ℝ} (hv₄ : 0 ≤ v₄)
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
    {La Ka Ba U Lf Kf Bf r : ℝ} (hLa : 0 ≤ La) (hKa : 0 ≤ Ka) (hBa : 0 ≤ Ba)
    (hU : 0 ≤ U) (hLf : 0 ≤ Lf) (hKf : 0 ≤ Kf) (hr : 0 < r)
    (hALip : ∀ x y, |a x-a y| ≤ La*|x-y|) (hADLip : ∀ x y, |a' x-a' y| ≤ Ka*|x-y|)
    (hABound : ∀ x, |a x| ≤ Ba) (hFBound : ∀ x, |f x| ≤ Bf) (hDfBound : ∀ x, |f' x| ≤ Lf)
    (hFLip : ∀ x z, |f x-f z| ≤ Lf*|x-z|)
    (hFTaylor : ∀ x z, |f z-f x-f' x*(z-x)| ≤ Kf*(z-x)^2)
    (u : C(Icc (0 : ℝ) d.T, ℝ)) (M : C(Icc (0 : ℝ) d.T, ℝ) → C(Icc (0 : ℝ) d.T, ℝ))
    (hBand : ∀ k, ‖k‖ < r → ∀ t, 0 ≤ u t ∧ u t ≤ U ∧ 0 ≤ (u+k) t ∧ (u+k) t ≤ U)
    (hOcc : ∀ v t, M v t = varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z v ω t) f) :
    let cl := scalarTimeClamp d.T hT.le
    let P := C(Icc (0 : ℝ) d.T, ℝ)
    let C := Ka*U^2+4*La*U+2*Ba
    let N := 2*(Real.sqrt (Real.sqrt (576*v₂^2))+2*U*Ba*v₄*Real.sqrt d.T)
    let K := (Kf*v₂+Lf*C*d.T*v₄^2)*(1+N^2*d.T)
    let Lip := Lf*v₂*N*Real.sqrt d.T
    (∀ v ω t, Z v ω t = z₀ ω+J v ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (cl s))^2*V ω (cl s)*a (Z v ω (cl s))) →
    ∃ R : P → Ω → P, ∃ DM : P →L[ℝ] P,
      (∀ k, Measurable (R k)) ∧ (∀ k t, DM k t = ∫ ω,V ω t*f' (Z u ω t)*R k ω t ∂μ) ∧
      ‖DM‖ ≤ Lip ∧ HasFDerivAt M DM u ∧
      ∀ k, ‖k‖ < r → ‖M (u+k)-M u-DM k‖ ≤ K*‖k‖^2 := by
  intro cl P C N K Lip hEq
  let admissible := Metric.ball u r
  have hNear : admissible ∈ 𝓝 u := Metric.ball_mem_nhds u hr
  have hBand' (v : P) (hv : v ∈ admissible) (t : Icc (0 : ℝ) d.T) :
      0 ≤ u t ∧ u t ≤ U ∧ 0 ≤ v t ∧ v t ≤ U := by
    change dist v u < r at hv
    rw [dist_eq_norm] at hv
    have h := hBand (v-u) hv t
    rwa [show u+(v-u) = v by abel] at h
  obtain ⟨R,DM,hRm,hApply,hNorm,hD,hAll⟩ := exists_varianceClockOccupation_hasFDerivAt_on_admissible
    hT μ ℱ hCompl W hW hWsq hW₂ V hVm hVa hV₀ hv₄ hV₂ hV₄ hFourth J Z hJm hZm hJM hJI
    z₀ hDa ha' hSign hf hf' hLa hKa hBa hU hLf hKf hALip hADLip hABound hFBound hDfBound hFLip hFTaylor
    u M admissible hNear hBand' hOcc hEq
  refine ⟨R,DM,hRm,hApply,hNorm,hD,fun k hk => ?_⟩
  have hIn : u+k ∈ admissible := by
    change dist (u+k) u < r
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hk
  simpa only [add_sub_cancel_left] using (hAll (u+k) hIn).2

end DufetelleMath.MathematicalFinance
