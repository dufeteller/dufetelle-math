/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.DeterministicItoMultiplierPathOfCompensators
import LSV.VariableBracketItoMultiplier
import LSV.StrongExistence.ScalarStoppedItoData
import LSV.LocalizedIntegralInitialValue

/-! True weighted noise and the pathwise product identity at a bounded stop. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV.OriginalLSVCoefficientValues

/-- The actual local Ito integral at a bounded stop admits a deterministic
time multiplier on the same stopped driver. Its product identity and
post-stop constancy hold on a common full event. -/
theorem IsContinuousLocalUnitClockItoIntegral.stopped_deterministic_multiplier
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) {W U : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hU : IsStronglyProgressive ℱ U) {J : Ω → C(Icc (0 : ℝ) d.T,ℝ)}
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le U) J)
    (σ : Ω → Icc (0 : ℝ) d.T) (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop (Icc (0 : ℝ) d.T))))
    (c c' : ℝ → ℝ) (hC : Continuous c) (hC' : Continuous c') (hcDer : ∀ t, HasDerivAt c (c' t) t)
    {K R D A : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hK : ∀ t ∈ Icc 0 d.T, |c t| ≤ K) (hD' : ∀ t ∈ Icc 0 d.T, |c' t| ≤ D)
    (hB : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      z.2 ≤ (σ z.1).val → |d.progressiveRealExtension hT.le U z.2 z.1| ≤ A)
    (hMb : ∀ᵐ w ∂μ, ∀ t, |J w (min t (σ w))| ≤ R) :
    let V := fun t w => W (min t (σ w)) w
    let θ := d.stoppedBracketDensity (fun _ _ => 1) σ
    let P := fun (t : Icc (0 : ℝ) d.T) w => c t.val*U t w
    ∃ N : Ω → C(Icc (0 : ℝ) d.T,ℝ), Measurable N ∧ Martingale (fun t w => N w t) ℱ μ ∧
      d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ V θ (d.progressiveRealExtension hT.le P) (fun t w => N w t) ∧
      Martingale (fun t w => (N w t)^2-∫ r in Ioc 0 t.val,(d.progressiveRealExtension hT.le P r w)^2*θ r w) ℱ μ ∧
      (∀ᵐ w ∂μ, ∀ t, σ w ≤ t → N w t=N w (σ w)) ∧
      (∀ᵐ w ∂μ, ∀ t,
        c t.val*J w (min t (σ w)) = N w t+
          ∫ r in Ioc 0 t.val,J w (min (scalarTimeClamp d.T hT.le r) (σ w))*c' r) := by
  intro V θ P
  let I := Icc (0 : ℝ) d.T
  let M (w : Ω) : C(I,ℝ) := ⟨fun t => J w (min t (σ w)),(J w).continuous.comp (continuous_id.min continuous_const)⟩
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  let F := d.progressiveRealExtension hT.le U
  let G (t : I) (_ : Ω) := c t.val
  let q (r : ℝ) (w : Ω) := (F r w)^2*θ r w
  have hGp : IsStronglyProgressive ℱ G := by
    intro t
    letI : MeasurableSpace Ω := ℱ t
    change StronglyMeasurable (fun z : Iic t × Ω => c z.1.val.val)
    exact (hC.measurable.comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp measurable_fst))).stronglyMeasurable
  have hθm : Measurable (Function.uncurry θ) := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const σ
    (d.finite_stoppingTime_measurable ℱ σ hσ)
  have hθn : ∀ᵐ z : Ω × ℝ ∂ν, 0 ≤ θ z.2 z.1 :=
    ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  obtain ⟨hVM,hV₂,hθi,hVq⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale
    hW.square_martingale hW.memLp_two hWc σ hσ
  obtain ⟨hMM,hMI,hMq₀⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT) hc W U hW hWc hU J hJ σ hσ A hA hB
  have hMq : Martingale (fun t w => (M w t)^2-∫ r in Ioc 0 t.val,q r w) ℱ μ := by
    have he (r : ℝ) (w : Ω) : (d.stoppedBracketDensity F σ r w)^2 = q r w := by
      by_cases h : r ≤ (σ w).val <;> simp [q,θ,stoppedBracketDensity,h]
    simpa only [M,ContinuousMap.coe_mk,F,he] using hMq₀
  have hVc (w : Ω) : Continuous (V · w) := (hWc w).comp (continuous_id.min continuous_const)
  have hMI' : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ V θ F (fun t w => M w t) := hMI
  obtain ⟨N,hNm,hNM,hNI,hNq,hMN⟩ := hMI'.exists_bounded_multiplier_with_compensators (hT := hT) hc
    hVM hVc hV₂ hθm hθi hθn hVq hU hMM G hGp (fun _ t => hK t.val t.2)
  have hNQ : Martingale (fun t w => (N w t)^2-∫ r in Ioc 0 t.val,(d.progressiveRealExtension hT.le P r w)^2*θ r w) ℱ μ := by
    simpa only [P,q,G,F,progressiveRealExtension,mul_pow,mul_assoc] using hNq
  have hFreeze : ∀ᵐ w ∂μ, ∀ t, σ w ≤ t → N w t = N w (σ w) := by
    apply d.continuous_martingale_constant_after_stop hT μ ℱ _ _ hNM hNQ
      hNI.integral_memLp (fun w => (N w).continuous) σ hσ
    apply ae_of_all _
    intro w s t hs hst
    have hD (u : I) : (∫ r in Ioc 0 u.val,(d.progressiveRealExtension hT.le P r w)^2*θ r w) =
        d.bracketDensityPrimitive (fun r w => (d.progressiveRealExtension hT.le P r w)^2) (min u (σ w)) w := by
      simpa only [mul_one] using d.stoppedBracketDensity_weighted_primitive
        (d.progressiveRealExtension hT.le P) (fun _ _ => 1) σ u w
    rw [hD t,hD s,min_eq_right (hs.trans hst),min_eq_right hs]
  have hMm : Measurable M := ContinuousMap.measurable_iff_eval.2 fun t =>
    ((hMM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hqm : Measurable (fun z : Ω × ℝ => q z.2 z.1) :=
    ((hMI.integrand_measurable.pow_const 2).mul hθm).comp measurable_swap
  have hqi := d.bracketEnergy_memLp_integrable_square μ θ F hθm hθn hMI.integrand_memLp
  have hIdentity := deterministicItoMultiplier_path_eq_of_compensators hT.le μ ℱ M N q c c'
    hC hC' hcDer hR hD hK hD' hMM hNM hMm hMb hNI.integral_memLp
    hMI.initial_zero hNI.initial_zero hMq hNq hMN hqm hqi
  exact ⟨N,hNm,hNM,hNI,hNQ,hFreeze,hIdentity⟩

end LSV.OriginalLSVCoefficientValues
