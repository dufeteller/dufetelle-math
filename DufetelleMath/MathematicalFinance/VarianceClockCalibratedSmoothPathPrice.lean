/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockCommonDriverCalibrationC11
import DufetelleMath.MathematicalFinance.VarianceClockSmoothPathPrice
import DufetelleMath.MathematicalFinance.VarianceClockBackwardAdjoint
import Foundations.Analysis.LocalDerivativeQuadraticRemainder

/-! Recalibrated smooth path price on the common variance-clock driver. -/

open Filter LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2850000

namespace DufetelleMath.MathematicalFinance

/-- The calibrated smooth common-driver price has the causal backward
calendar L² adjoint and a quadratic uniform target-price remainder. -/
theorem exists_varianceClock_calibrated_smooth_path_price_adjoint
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
    (g₀ : C(Icc (0 : ℝ) d.T, ℝ)) (hg₀ : ∀ t, 0 < g₀ t)    (payoff : C(Icc (0 : ℝ) d.T,ℝ) → ℝ)
    (Dpayoff : C(Icc (0 : ℝ) d.T,ℝ) → C(Icc (0 : ℝ) d.T,ℝ) →L[ℝ] ℝ)
    {B L K : ℝ} (hp : Continuous payoff) (hDp : Continuous Dpayoff) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hPB : ∀ x, |payoff x| ≤ B) (hDPB : ∀ x, ‖Dpayoff x‖ ≤ L)
    (hPLip : ∀ x z, |payoff x-payoff z| ≤ L*‖x-z‖)
    (hPT : ∀ x z, |payoff z-payoff x-Dpayoff x (z-x)| ≤ K*‖z-x‖^2) :
    let P := C(Icc (0 : ℝ) d.T,ℝ)
    let ν := varianceClockTimeMeasure d.T
    let cl := scalarTimeClamp d.T hT.le
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ (J Z : P → Ω → P) (M U : P → P) (R : Icc (0 : ℝ) d.T × Icc (0 : ℝ) d.T → ℝ)
      (p adj : Lp ℝ 2 ν) (DP D : P →L[ℝ] ℝ),
      (∀ v, Measurable (J v) ∧ Martingale (fun t ω => J v ω t) ℱc μ ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱc W
          (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => J v ω t) ∧
        Measurable (Z v) ∧ StronglyAdapted ℱc (fun t ω => Z v ω t) ∧
        ∀ ω t, Z v ω t = z₀ ω+J v ω t-∫ s in (0 : ℝ)..(t : ℝ),
          (v (cl s))^2*V ω (cl s)*a (Z v ω (cl s))) ∧
      (∀ v t, M v t = varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z v ω t) f) ∧
      (∀ᶠ g in 𝓝 g₀, (∀ t, 0 < U g t) ∧ (U g)^2*M (U g) = g ∧
        ∀ v, (∀ t, 0 < v t) → v^2*M v = g → v = U g) ∧
      Measurable R ∧ (∀ t s, t < s → R (t,s) = 0) ∧
      (∀ᵐ s ∂ν, p s = 2*U g₀ s*M (U g₀) s*adj s +
        ∫ t in Ici s,R (t,s)*((U g₀ t)^2*adj t) ∂ν) ∧
      (∀ w : Lp ℝ 2 ν, (∀ᵐ s ∂ν, p s = 2*U g₀ s*M (U g₀) s*w s +
        ∫ t in Ici s,R (t,s)*((U g₀ t)^2*w t) ∂ν) → w = adj) ∧
      HasFDerivAt (fun v => ∫ ω,payoff (Z v ω) ∂μ) DP (U g₀) ∧
      (∀ k, DP k = ∫ t,p t*k t ∂ν) ∧
      HasFDerivAt (fun g => ∫ ω,payoff (Z (U g) ω) ∂μ) D g₀ ∧
      (∀ k, D k = ∫ t,adj t*k t ∂ν) ∧
      ∃ C ≥ 0, ∀ᶠ g in 𝓝 g₀,
        |(∫ ω,payoff (Z (U g) ω) ∂μ)-(∫ ω,payoff (Z (U g₀) ω) ∂μ)-
          (∫ t,adj t*(g-g₀) t ∂ν)| ≤ C*‖g-g₀‖^2 := by
  intro P ν cl ℱc
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  obtain ⟨J,Z,hData,R₀,hR₀,U,hCal,hDU,C₂,hC₂,hULip⟩ := exists_varianceClock_calibration_localC11_from_driver
    hT μ ℱ W hW hWsq hW₂ hWc V hVm hVa hV₀ hv₄ hm hMean hDV hV₂ hV₄ hFourth z₀ hz₀
    hDa ha' hSign hf hf' hLa hKa hBa hLf hKf hfmin hALip hADLip hABound hFRange hDfBound hFLip hFTaylor
    g₀ hg₀
  have hJm (v : P) := (hData v).1
  have hJM (v : P) := (hData v).2.1
  have hJI (v : P) := (hData v).2.2.1
  have hZm (v : P) := (hData v).2.2.2.1
  have hEq (v : P) := (hData v).2.2.2.2.2
  have hComp : relativeCompletedFiltration μ ℱc = ℱc := relativeCompletedFiltration_idempotent μ ℱ
  have hWcM := martingale_relativeCompleted μ ℱ W hW
  have hWcsq := martingale_relativeCompleted μ ℱ _ hWsq
  have hVca : StronglyAdapted ℱc (fun t ω => V ω t) :=
    fun t => (hVa t).mono (le_relativeCompletedFiltration μ ℱ t)
  have hV₁ (t : Icc (0 : ℝ) d.T) : Integrable (fun ω => V ω t) μ :=
    (hV₂ t).1.integrable (by norm_num)
  have hSecond (t : Icc (0 : ℝ) d.T) : (∫ ω,(V ω t)^2 ∂μ) ≤ v₂^2 := by
    simpa only [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hV₂ t).2 2
  have hv₂ : 0 ≤ v₂ := (Real.sqrt_nonneg _).trans (hV₂ t₀).2
  have hmmax : 0 ≤ mmax := hm.le.trans ((hMean t₀).1.trans (hMean t₀).2)
  have hFBound (x : ℝ) : |f x| ≤ fmax := by
    rw [abs_of_nonneg (hfmin.le.trans (hFRange x).1)]
    exact (hFRange x).2
  let occ := fun (v : P) t => varianceClockOccupation μ (fun ω => V ω t) (fun ω => Z v ω t) f
  let M (v : P) : P := ⟨occ v,continuous_varianceClockOccupation hV₁ hDV
    (fun t => ((ContinuousMap.measurable_eval t).comp (hZm v)).aemeasurable)
    (ae_of_all _ fun ω => (Z v ω).continuous) hf hFBound⟩
  have hM (v : P) (t : Icc (0 : ℝ) d.T) : M v t = occ v t := rfl
  have hMPos (v : P) (t : Icc (0 : ℝ) d.T) : 0 < M v t := by
    obtain ⟨hLo,_⟩ := varianceClockOccupation_mem_Icc hfmin.le (hV₁ t) (ae_of_all _ (fun ω => hV₀ ω t))
      ((ContinuousMap.measurable_eval t).comp (hZm v)).aemeasurable hf.measurable hFRange
    exact (mul_pos hfmin (hm.trans_le (hMean t).1)).trans_le hLo
  let u := U g₀
  have hPos (t : Icc (0 : ℝ) d.T) : 0 < u t := (hCal g₀ (Metric.mem_ball_self hR₀)).1 t
  obtain ⟨tMin,_,hMin⟩ := isCompact_univ.exists_isMinOn ⟨t₀,mem_univ _⟩ u.continuous.continuousOn
  let r := min (u tMin/2) 1
  have hr : 0 < r := lt_min (div_pos (hPos tMin) (by norm_num)) zero_lt_one
  let Umax := ‖u‖+1
  have hUmax : 0 ≤ Umax := by dsimp only [Umax]; positivity
  have hBand (v : P) (hv : v ∈ Metric.ball u r) (t : Icc (0 : ℝ) d.T) :
      0 ≤ u t ∧ u t ≤ Umax ∧ 0 ≤ v t ∧ v t ≤ Umax := by
    rw [Metric.mem_ball,dist_eq_norm] at hv
    have hΔ := abs_lt.mp (((v-u).norm_coe_le_norm t).trans_lt hv)
    change -r < v t-u t ∧ v t-u t < r at hΔ
    have hmin : u tMin ≤ u t := hMin (mem_univ t)
    have hmax : u t ≤ ‖u‖ := (le_abs_self _).trans (u.norm_coe_le_norm t)
    have hr₁ : r ≤ u tMin/2 := min_le_left _ _
    have hr₂ : r ≤ 1 := min_le_right _ _
    exact ⟨(hPos t).le,by dsimp only [Umax]; linarith only [hmax],
      by linarith only [hΔ.1,hr₁,hmin,hPos tMin],
      by dsimp only [Umax]; linarith only [hΔ.2,hmax,hr₂]⟩
  have hCal' : ∀ᶠ g in 𝓝 g₀, (∀ t, 0 < U g t) ∧ (U g)^2*M (U g) = g ∧
      ∀ v, (∀ t, 0 < v t) → v^2*M v = g → v = U g := by
    filter_upwards [Metric.ball_mem_nhds g₀ hR₀] with g hg
    obtain ⟨h₁,h₂,h₃⟩ := hCal g hg
    exact ⟨h₁,ContinuousMap.ext h₂,fun v hv he => h₃ v hv (fun t => congrArg (fun w : P => w t) he)⟩
  obtain ⟨_,DM,_,_,_,hDM,_⟩ := exists_varianceClockOccupation_hasFDerivAt_on_admissible hT μ ℱc hComp
    W hWcM hWcsq hW₂ V hVm hVca hV₀ hv₄ hV₂ hV₄ hFourth J Z hJm hZm hJM hJI z₀ hDa ha' hSign
    hf hf' hLa hKa hBa hUmax hLf hKf hALip hADLip hABound hFBound hDfBound hFLip hFTaylor
    u M (Metric.ball u r) (Metric.ball_mem_nhds u hr) hBand hM hEq
  let KP := Lf*v₂*(2*(2*Real.sqrt mmax+2*Umax*Ba*v₂*Real.sqrt d.T))
  have hKP : 0 ≤ KP := by dsimp only [KP]; positivity
  have hCausal (k : P) (t : Icc (0 : ℝ) d.T) : |DM k t| ≤ KP*
      Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 d.T hT.le s))^2) := by
    apply abs_varianceClock_causal_derivative_apply_le hT.le M u DM hDM hKP hr _ k t
    intro v hv s
    have hBox (t : Icc (0 : ℝ) d.T) : 0 ≤ v t ∧ v t ≤ Umax ∧ 0 ≤ u t ∧ u t ≤ Umax := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hBand v (Metric.mem_ball.mpr (by rwa [dist_eq_norm])) t
      exact ⟨h₃,h₄,h₁,h₂⟩
    exact abs_varianceClockOccupation_sub_le_commonDriver hT μ ℱc W hWcM hWcsq hW₂ v u V hVca hV₀
      hV₁ hmmax hv₂ (fun t => (hMean t).2) (fun t => (hV₂ t).1.integrable_sq) hSecond
      (J v) (J u) (Z v) (Z u) (hJm v) (hJm u) (hZm v) (hZm u) (hJM v) (hJM u) (hJI v) (hJI u)
      hDa ha' hSign f hf.measurable hLf hFBound hFLip hUmax hBa hBox hABound z₀ (hEq v) (hEq u) s
  let price := fun v => ∫ ω,payoff (Z v ω) ∂μ
  obtain ⟨_,DP,hDP,_,hNorm,CP,hCP,hQR⟩ := exists_varianceClock_smooth_path_price_hasFDerivAt
    hT μ ℱc hComp W hWcM hWcsq hW₂ V hVm hVca hV₀ hv₄ (fun t => (hV₂ t).1.integrable_sq)
    hSecond hV₄ hFourth J Z hJm hZm hJM hJI z₀ a a' hDa ha' hSign hLa hKa hBa hUmax
    hALip hADLip hABound u (Metric.ball u r) (Metric.ball_mem_nhds u hr) hBand hEq payoff Dpayoff
    hp hDp hL hK hPB hDPB hPLip hPT
  have hUR : ∀ᶠ g in 𝓝 g₀, ‖U g-U g₀-fderiv ℝ U g₀ (g-g₀)‖ ≤ C₂*‖g-g₀‖^2 := by
    have hrG : 0 < R₀/4 := by positivity
    filter_upwards [Metric.ball_mem_nhds g₀ hrG] with g hg
    apply Analysis.norm_taylor_remainder_le_of_derivative_lipschitz U (fderiv ℝ U) g₀ hC₂ _ _ hg
    · intro w hw
      exact hDU w (Metric.ball_subset_ball (by linarith only [hR₀]) hw)
    · intro w hw
      exact hULip g₀ (Metric.mem_closedBall_self hrG.le) w (Metric.ball_subset_closedBall hw)
  obtain ⟨R,p,adj,hR,hS,_,hSource,hQ,hV,hFinal,hDerivative,C,hC,hRemainder⟩ :=
    exists_varianceClock_calibrated_price_L2_adjoint hT.le M U price g₀ DM (fderiv ℝ U g₀) DP hKP
      (mul_nonneg hL (by positivity)) hCP hC₂ hPos (hMPos u) hDM
      (hDU g₀ (Metric.mem_ball_self hR₀)) hDP (hCal'.mono fun _ h => h.2.1) hCausal hNorm hQR hUR
  exact ⟨J,Z,M,U,R,p,adj,DP,DP.comp (fderiv ℝ U g₀),hData,hM,hCal',hR,hS,hQ,hV,hDP,hSource,
    hFinal,hDerivative,C,hC,hRemainder⟩

end DufetelleMath.MathematicalFinance
