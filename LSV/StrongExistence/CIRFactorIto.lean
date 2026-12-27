/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CIRFactorUniqueness
import LSV.StrongExistence.StoppedPriceDifference

/-! Pathwise uniqueness for genuine local CIR factor integrals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace LSV.OriginalLSVCoefficientValues

/-- Positive CIR solutions with the same initial value and Brownian motion
are indistinguishable. The two Itô equations use the ordinary local
unit-clock certificates, and no martingale or bracket of the difference
is assumed. The coefficient record is used only for the time horizon and
the existing Itô API, independently of its factor coefficients. -/
theorem cir_positive_pathwise_unique
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (B : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hBc : ∀ ω, Continuous (B · ω))
    (X Y J K : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (κ θ σ : ℝ)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
      (d.progressiveRealExtension hT.le (fun t ω => σ * Real.sqrt (X ω t))) J)
    (hK : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
      (d.progressiveRealExtension hT.le (fun t ω => σ * Real.sqrt (Y ω t))) K)
    (hEX : ∀ᵐ ω ∂μ, ∀ t,
      X ω t = X ω ⟨0,le_rfl,hT.le⟩ + J ω t +
        ∫ s in Ioc 0 t.val, κ * (θ - X ω (scalarTimeClamp d.T hT.le s)))
    (hEY : ∀ᵐ ω ∂μ, ∀ t,
      Y ω t = Y ω ⟨0,le_rfl,hT.le⟩ + K ω t +
        ∫ s in Ioc 0 t.val, κ * (θ - Y ω (scalarTimeClamp d.T hT.le s)))
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0,le_rfl,hT.le⟩ = Y ω ⟨0,le_rfl,hT.le⟩)
    (hpos : ∀ᵐ ω ∂μ, ∀ t, 0 < X ω t ∧ 0 < Y ω t) :
    X =ᵐ[μ] Y := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let a := fun (t : Icc (0 : ℝ) d.T) ω => σ * Real.sqrt (X ω t)
  let b := fun (t : Icc (0 : ℝ) d.T) ω => σ * Real.sqrt (Y ω t)
  have hX : Measurable X := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hXa t).mono (ℱ.le t)).measurable)
  have hY : Measurable Y := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hYa t).mono (ℱ.le t)).measurable)
  have haA : StronglyAdapted ℱ a := fun t =>
    ((hXa t).measurable.sqrt.const_mul σ).stronglyMeasurable
  have hbA : StronglyAdapted ℱ b := fun t =>
    ((hYa t).measurable.sqrt.const_mul σ).stronglyMeasurable
  have ha := haA.isStronglyProgressive_of_continuous (fun ω =>
    continuous_const.mul (Real.continuous_sqrt.comp (X ω).continuous))
  have hb := hbA.isStronglyProgressive_of_continuous (fun ω =>
    continuous_const.mul (Real.continuous_sqrt.comp (Y ω).continuous))
  have hJ₀ := hJ.initial_zero
  have hK₀ := hK.initial_zero
  have hJ' := hJ
  have hK' := hK
  obtain ⟨ρ, hρ, _, hρe, hJs⟩ := hJ'
  obtain ⟨stopY, hStopY, _, hExY, hKs⟩ := hK'
  let r := fun n : ℕ => (n + 1 : ℝ)
  let χX := fun n ω => positiveFactorExit hT.le (r n) (X ω)
  let χY := fun n ω => positiveFactorExit hT.le (r n) (Y ω)
  let τ := fun n ω => min (min (ρ n ω) (stopY n ω)) (min (χX n ω) (χY n ω))
  have hτ (n : ℕ) : IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [τ, χX, χY, WithTop.coe_min] using ((hρ n).min (hStopY n)).min
      ((positiveFactorExit_isStoppingTime ℱ X hXa (r n)).min
        (positiveFactorExit_isStoppingTime ℱ Y hYa (r n)))
  have htend : ∀ᵐ ω ∂μ, ∃ j : ℕ, ∀ n ≥ j, (τ n ω).val = d.T := by
    filter_upwards [hρe,hExY,hpos] with ω hρω hExYω hpos
    obtain ⟨j₁,h₁⟩ := hρω
    obtain ⟨j₂,h₂⟩ := hExYω
    obtain ⟨j₃,h₃⟩ := positiveFactorExit_exhausts hT.le (X ω) (fun t => (hpos t).1)
    obtain ⟨j₄,h₄⟩ := positiveFactorExit_exhausts hT.le (Y ω) (fun t => (hpos t).2)
    refine ⟨max (max j₁ j₂) (max j₃ j₄), fun n hn => ?_⟩
    have hij := (le_max_left (max j₁ j₂) (max j₃ j₄)).trans hn
    have hik := (le_max_right (max j₁ j₂) (max j₃ j₄)).trans hn
    change min (min (ρ n ω).val (stopY n ω).val) (min (χX n ω).val (χY n ω).val) = d.T
    rw [h₁ n ((le_max_left _ _).trans hij), h₂ n ((le_max_right _ _).trans hij),
      show (χX n ω).val = d.T from h₃ n ((le_max_left _ _).trans hik),
      show (χY n ω).val = d.T from h₄ n ((le_max_right _ _).trans hik)]
    simp
  have hzero (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t, X ω (min t (τ n ω)) = Y ω (min t (τ n ω)) := by
    let W := fun (t : Icc (0 : ℝ) d.T) ω => B (min t (τ n ω)) ω
    let A := fun (t : Icc (0 : ℝ) d.T) ω => J ω (min t (τ n ω))
    let C := fun (t : Icc (0 : ℝ) d.T) ω => K ω (min t (τ n ω))
    let Θ := d.stoppedBracketDensity (fun _ _ => 1) (τ n)
    have hτρ (ω : Ω) : τ n ω ≤ ρ n ω := (min_le_left _ _).trans (min_le_left _ _)
    have hτY (ω : Ω) : τ n ω ≤ stopY n ω := (min_le_left _ _).trans (min_le_right _ _)
    have hAJ := (show d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
      (d.progressiveRealExtension hT.le a) J from hJ).finite_at_smaller_stop (hT := hT) hc hB hBc ha hJs n
      (hρ n) (hτ n) hτρ
    have hCK := (show d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
      (d.progressiveRealExtension hT.le b) K from hK).finite_at_smaller_stop (hT := hT) hc hB hBc hb hKs n
      (hStopY n) (hτ n) hτY
    have hAM := hJs.martingale_at_smaller_stop (hT := hT) n (hτ n) hτρ
    have hCM := hKs.martingale_at_smaller_stop (hT := hT) n (hτ n) hτY
    obtain ⟨hWM,hW2,hiΘ,hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ B hB.martingale
      hB.square_martingale hB.memLp_two hBc (τ n) (hτ n)
    have hτm := d.finite_stoppingTime_measurable ℱ (τ n) (hτ n)
    have hΘm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const (τ n) hτm
    obtain ⟨_,hQ⟩ := d.finiteBracketIntegrals_difference_compensator hT μ ℱ hc Θ hΘm hiΘ
      (fun s ω => indicator_nonneg (fun _ _ => zero_le_one) _) W hWM hWQ hW2
      (fun ω => (hBc ω).comp (continuous_id.min continuous_const)) a b A C ha hb hAJ hCK hAM hCM
    let N := fun t ω => A t ω - C t ω
    have hN₀ : ∀ᵐ ω ∂μ, N t₀ ω = 0 := by
      filter_upwards [hJ₀,hK₀] with ω hj hk
      dsimp only [N,A,C]
      rw [min_eq_left (show t₀ ≤ τ n ω from (τ n ω).property.1)]
      exact sub_eq_zero.mpr (hj.trans hk.symm)
    have hE : ∀ᵐ ω ∂μ, ∀ t,
        X ω (min t (τ n ω)) - Y ω (min t (τ n ω)) = N t ω +
        ∫ s in Ioc 0 (min t (τ n ω)).val,
          -κ * (X ω (scalarTimeClamp d.T hT.le s) - Y ω (scalarTimeClamp d.T hT.le s)) := by
      filter_upwards [hEX,hEY,hinit] with ω hx hy h₀ t
      let u := min t (τ n ω)
      have hi (Z : Ω → C(Icc (0 : ℝ) d.T, ℝ)) :
          IntegrableOn (fun s => κ * (θ - Z ω (scalarTimeClamp d.T hT.le s))) (Ioc 0 u.val) := by
        apply Continuous.integrableOn_Ioc
        exact continuous_const.mul (continuous_const.sub ((Z ω).continuous.comp (scalarTimeClamp d.T hT.le).continuous))
      rw [hx u, hy u, h₀]
      dsimp only [N,A,C,u]
      have h := integral_sub (hi X) (hi Y)
      have he : (∫ s in Ioc 0 (min t (τ n ω)).val,
          -κ * (X ω (scalarTimeClamp d.T hT.le s) - Y ω (scalarTimeClamp d.T hT.le s))) =
          (∫ s in Ioc 0 u.val, κ * (θ - X ω (scalarTimeClamp d.T hT.le s))) -
            (∫ s in Ioc 0 u.val, κ * (θ - Y ω (scalarTimeClamp d.T hT.le s))) := by
        rw [← h]
        apply integral_congr_ae
        exact ae_of_all _ (fun s => by dsimp only [Pi.sub_apply]; ring)
      rw [he]
      ring
    have hr : 0 < r n := by dsimp [r]; positivity
    have hcap : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 d.T, s ≤ (τ n ω).val →
        X ω (scalarTimeClamp d.T hT.le s) ∈ Icc (r n)⁻¹ (r n) ∧
        Y ω (scalarTimeClamp d.T hT.le s) ∈ Icc (r n)⁻¹ (r n) := ae_of_all _ (fun ω s hs h =>
      ⟨mem_Icc_of_positive_time_before_factor_exit hT.le (Ioc_subset_Icc_self hs) hs.1 (X ω)
        (h.trans ((min_le_right _ _).trans (min_le_left _ _))),
       mem_Icc_of_positive_time_before_factor_exit hT.le (Ioc_subset_Icc_self hs) hs.1 (Y ω)
        (h.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩)
    apply cir_stopped_factor_difference_zero hT.le μ ℱ X Y hX hY κ σ (τ n) hτm N hN₀ hinit hE
      (r n)⁻¹ (r n) (inv_pos.mpr hr) hr.le hcap
    convert hQ using 1
    ext t ω
    congr 1
    simp only [Θ, stoppedBracketDensity, a, b, progressiveRealExtension]
    have hset : Ioc (0 : ℝ) (min t (τ n ω)).val = Ioc 0 t.val ∩ Iic (τ n ω).val :=
      (Ioc_inter_Iic (0 : ℝ) t.val (τ n ω).val).symm
    rw [hset, ← setIntegral_indicator measurableSet_Iic]
    apply integral_congr_ae
    apply ae_of_all
    intro s
    by_cases h : s ∈ Iic (τ n ω).val <;> simp [h]
  filter_upwards [htend, ae_all_iff.2 hzero] with ω ⟨j,hj⟩ he
  apply ContinuousMap.ext
  intro t
  have ht : t ≤ τ j ω := by
    change t.val ≤ (τ j ω).val
    rw [hj j le_rfl]
    exact t.property.2
  simpa only [min_eq_left ht] using he j t

end LSV.OriginalLSVCoefficientValues
