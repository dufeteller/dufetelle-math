/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ExpectedPathPriceDerivative
import DufetelleMath.MathematicalFinance.VarianceClockHeightPathRemainder
import DufetelleMath.MathematicalFinance.VarianceClockCausalL2Extension
import DufetelleMath.MathematicalFinance.VarianceClockOccupationFrechet

/-! Differentiation of bounded smooth payoffs on the common-driver variance-clock family. -/

open Filter LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

/-- Bounded smooth payoffs of a common-driver Lamperti path have a
square-integrable height sensitivity and a uniform quadratic remainder. -/
theorem exists_varianceClock_smooth_path_price_hasFDerivAt
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hCompl : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (V : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hVm : Measurable V)
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t)) (hV₀ : ∀ ω t, 0 ≤ V ω t)
    {v₂ v₄ : ℝ} (hv₄ : 0 ≤ v₄)
    (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hSecond : ∀ t, (∫ ω,(V ω t)^2 ∂μ) ≤ v₂^2)
    (hV₄ : ∀ t, Integrable (fun ω => (V ω t)^4) μ)
    (hFourth : ∀ t, (∫ ω,(V ω t)^4 ∂μ) ≤ v₄^4) :
    let P := C(Icc (0 : ℝ) d.T,ℝ)
    let cl := scalarTimeClamp d.T hT.le
    ∀ (J Z : P → Ω → P), (∀ u, Measurable (J u)) → (∀ u, Measurable (Z u)) →
      (∀ u, Martingale (fun t ω => J u ω t) ℱ μ) →
      (∀ u, d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
        (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J u ω t)) →
    ∀ (z₀ : Ω → ℝ) (a a' : ℝ → ℝ),
      (∀ z, HasDerivAt a (a' z) z) → Continuous a' → (∀ z, 0 ≤ a' z) →
    ∀ {La Ka Ba U : ℝ}, 0 ≤ La → 0 ≤ Ka → 0 ≤ Ba → 0 ≤ U →
      (∀ x y, |a x-a y| ≤ La*|x-y|) → (∀ x y, |a' x-a' y| ≤ Ka*|x-y|) →
      (∀ x, |a x| ≤ Ba) →
    ∀ (u : P) (admissible : Set P), admissible ∈ 𝓝 u →
      (∀ v ∈ admissible, ∀ t, 0 ≤ u t ∧ u t ≤ U ∧ 0 ≤ v t ∧ v t ≤ U) →
      (∀ v ω t, Z v ω t = z₀ ω+J v ω t-∫ s in (0 : ℝ)..(t : ℝ),
        (v (cl s))^2*V ω (cl s)*a (Z v ω (cl s))) →
    ∀ (payoff : P → ℝ) (Dpayoff : P → P →L[ℝ] ℝ) {B L K : ℝ},
      Continuous payoff → Continuous Dpayoff → 0 ≤ L → 0 ≤ K →
      (∀ x, |payoff x| ≤ B) → (∀ x, ‖Dpayoff x‖ ≤ L) →
      (∀ x z, |payoff x-payoff z| ≤ L*‖x-z‖) →
      (∀ x z, |payoff z-payoff x-Dpayoff x (z-x)| ≤ K*‖z-x‖^2) →
    let price := fun v => ∫ ω,payoff (Z v ω) ∂μ
    let q := ContinuousMap.toLp (E := ℝ) 2 (varianceClockTimeMeasure d.T) ℝ
    let N := 2*(Real.sqrt (Real.sqrt (576*v₂^2))+2*U*Ba*v₄*Real.sqrt d.T)
    ∃ (R : P → Ω → P) (DP : P →L[ℝ] ℝ), HasFDerivAt price DP u ∧
      (∀ k, DP k = ∫ ω,Dpayoff (Z u ω) (R k ω) ∂μ) ∧
      (∀ k, ‖DP k‖ ≤ (L*N)*‖q k‖) ∧
      ∃ C ≥ 0, ∀ᶠ v in 𝓝 u, |price v-price u-DP (v-u)| ≤ C*‖v-u‖^2 := by
  intro P cl J Z hJm hZm hJM hJI z₀ a a' hDa ha' hSign La Ka Ba U hLa hKa hBa hU
    hLip hLip' hBound u admissible hNear hBand hEq payoff Dpayoff B L K hp hDp hL hK hPB hDPB
    hPLip hPT price q N
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have ha : Continuous a := continuous_iff_continuousAt.mpr (fun z => (hDa z).continuousAt)
  have hNoise := varianceClock_Ito_noise_linearCombination_ae hT hW hWsq hW₂ (fun t ω => V ω t) J hJI
  obtain ⟨R,hRm,hREq,hRLinear⟩ := exists_varianceClock_measurable_heightVariation hT.le μ u V (Z u)
    hVm (hZm u) J hJm hNoise ha ha'
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let c := Ka*U^2+4*La*U+2*Ba
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let A := fun ω => c*(∫ s in (0 : ℝ)..d.T,V ω (cl s))
  let tT : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  have hA : MemLp A 2 μ := by
    have hh := (varianceClock_quadraticClock_second_moment hT μ ℱ (ContinuousMap.const _ 1) V
      hVa hV₀ hV₂ hSecond tT).1.const_mul c
    simpa only [A,cl,tT,intervalIntegral.integral_of_le hT.le,ContinuousMap.const_apply,one_pow,one_mul] using hh
  have hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω := ae_of_all _ (fun ω =>
    mul_nonneg hc (intervalIntegral.integral_nonneg_of_forall hT.le (fun s => hV₀ ω (cl s))))
  have hBudgets (k : P) (hk : ‖k‖ < r) :
      let δ := fun ω => ‖Z (u+k) ω-Z u ω‖
      MemLp δ 4 μ ∧ (∫ ω,δ ω ∂μ) ≤ N*‖q k‖ ∧
        Real.sqrt (∫ ω,(δ ω)^4 ∂μ) ≤ (N*‖q‖)^2*‖k‖^2 ∧
        ∀ᵐ ω ∂μ, ‖Z (u+k) ω-Z u ω-R k ω‖ ≤ A ω*(‖k‖^2+(δ ω)^2) := by
    intro δ
    let v := u+k
    have hv : v ∈ admissible := hBall (by rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]; exact hk)
    have hRect := hBand v hv
    have hInc : v-u = k := add_sub_cancel_left u k
    obtain ⟨hδ,hNδ⟩ := varianceClock_transformed_coupling_L4 hT μ ℱ hCompl W hW hWsq hW₂ u v V
      hVa hV₀ hv₄ hV₂ hSecond hV₄ hFourth (J u) (J v) (Z u) (Z v) (hJm u) (hJm v)
      (hZm u) (hZm v) (hJM u) (hJM v) (hJI u) (hJI v) hDa ha' hSign
      (ContinuousMap.id ℝ) (hPlus := 1) (by norm_num) hU hBa (fun x y => by simp) hRect hBound
      z₀ (hEq u) (hEq v)
    have hEqδ (ω : Ω) : ‖(ContinuousMap.id ℝ).comp (Z u ω)-(ContinuousMap.id ℝ).comp (Z v ω)‖ = δ ω := by
      rw [ContinuousMap.id_comp,ContinuousMap.id_comp,norm_sub_rev]
    simp only [hEqδ,mul_one] at hδ hNδ
    have hE : Real.sqrt (∫ s in Ioc (0 : ℝ) d.T,(u (cl s)-v (cl s))^2) = ‖q k‖ := by
      rw [show ‖q k‖ = _ from norm_varianceClockTime_toLp hT.le k,intervalIntegral.integral_of_le hT.le]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s _
      change (u (cl s)-(u+k) (cl s))^2 = (k (cl s))^2
      rw [ContinuousMap.add_apply]
      ring
    have hSharp : lpNorm δ 4 μ ≤ N*‖q k‖ := by simpa only [N,cl,hE] using hNδ
    have hFirst : (∫ ω,δ ω ∂μ) ≤ lpNorm δ 4 μ := by
      have hOne := hδ.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      rw [show (∫ ω,δ ω ∂μ) = lpNorm δ 1 μ from by
        rw [lpNorm_one_eq_integral_norm hOne.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ (fun ω => (Real.norm_of_nonneg (norm_nonneg _)).symm))]
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      exact ENNReal.toReal_mono hδ.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    have hUniform := hSharp.trans (mul_le_mul_of_nonneg_left (q.le_opNorm k) hN)
    have hFourthDiff := (sqrt_integral_fourth_le_of_lpNorm_le hδ hUniform).2
    refine ⟨hδ,hFirst.trans hSharp,hFourthDiff.trans_eq (by ring),?_⟩
    have hNoise' : J k =ᵐ[μ] fun ω => J v ω-J u ω := by
      simpa only [one_smul,hInc] using hNoise v u 1
    filter_upwards [hNoise'] with ω hJω
    let J₀ := ContinuousMap.const _ (z₀ ω)+J u ω
    let J₁ := ContinuousMap.const _ (z₀ ω)+J v ω
    have hSources (t : Icc (0 : ℝ) d.T) : J k ω t = J₁ t-J₀ t := by
      rw [hJω,ContinuousMap.sub_apply]
      change J v ω t-J u ω t = z₀ ω+J v ω t-(z₀ ω+J u ω t)
      ring
    have hK (t : Icc (0 : ℝ) d.T) : k t = v t-u t := by rw [← hInc,ContinuousMap.sub_apply]
    have hR (t : Icc (0 : ℝ) d.T) :
        R k ω t = J₁ t-J₀ t-∫ s in (0 : ℝ)..(t : ℝ),
          (u (cl s))^2*V ω (cl s)*a' (Z u ω (cl s))*R k ω (cl s)+
          2*u (cl s)*(v (cl s)-u (cl s))*V ω (cl s)*a (Z u ω (cl s)) := by
      have hh := hREq k ω t
      have hcl (s : ℝ) : projIcc 0 d.T hT.le s = cl s := by
        apply Subtype.ext
        rfl
      simp only [hcl] at hh
      conv at hh => rhs; rw [hSources]
      simpa only [hK] using hh
    have hh := norm_varianceClock_height_path_remainder_le hT.le u v (V ω) (Z u ω) (Z v ω)
      (R k ω) J₀ J₁ (hV₀ ω) hDa ha' hSign hLa hKa hBa hU hLip hLip' hBound hRect
      (hEq u ω) (hEq v ω) hR
    simpa only [A,c,cl,hInc,v,δ] using hh
  obtain ⟨DP,hD,hDP,hBnd,hRem⟩ := DufetelleMath.MeasureTheory.exists_expected_path_price_hasFDerivAt
    μ u q Z R (fun v => (hZm v).aestronglyMeasurable) (fun k => (hRm k).aestronglyMeasurable)
    hRLinear hA hA₀ hp hDp hr hL hK hN (sq_nonneg _) hPB hDPB hPLip hPT hBudgets
  refine ⟨R,DP,hD,hDP,hBnd,Real.sqrt (∫ ω,(K+L*A ω)^2 ∂μ)*(1+(N*‖q‖)^2),by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv
  rw [Metric.mem_ball,dist_eq_norm] at hv
  simpa only [add_sub_cancel] using hRem (v-u) hv

end DufetelleMath.MathematicalFinance
