/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedBracketPieceRestriction
import LSV.LocalizedUnitClockIntegralUniqueness
import LSV.LocalizedAEContinuousMartingaleStopping
import LSV.FiniteHorizonBrownianMartingales

/-! A common smaller stopping time for genuine integrals and compensators. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- Move a continuous product compensator from a given stop to a smaller
one. The primitive only needs to be continuous almost surely. -/
theorem continuous_cross_compensator_smaller_stop
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (X Y : Icc (0 : ℝ) d.T → Ω → ℝ) (c : ℝ → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ ω, Continuous (X · ω)) (hYc : ∀ ω, Continuous (Y · ω))
    (hcm : Measurable (fun w : ℝ × Ω => c w.1 w.2))
    (hci : ∀ᵐ ω ∂μ, IntegrableOn (c · ω) (Ioc 0 d.T))
    (σ τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0 : ℝ) d.T))))
    (hle : ∀ ω, τ ω ≤ σ ω)
    (hQ : Martingale (fun t ω => X (min t (σ ω)) ω * Y (min t (σ ω)) ω -
      d.bracketDensityPrimitive c (min t (σ ω)) ω) ℱ μ) :
    Martingale (fun t ω => X (min t (τ ω)) ω * Y (min t (τ ω)) ω -
      d.bracketDensityPrimitive (d.stoppedBracketDensity c τ) t ω) ℱ μ := by
  let : Nonempty (Icc (0 : ℝ) d.T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hc : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ) d.T => d.bracketDensityPrimitive c t ω) := by
    filter_upwards [hci] with ω hi
    have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hi
    have hm : ContinuousOn (fun t => ∫ r in 0..t, c r ω) (Icc 0 d.T) := by
      simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval' hh
        (a := 0) left_mem_uIcc
    convert hm.comp_continuous continuous_subtype_val (fun t => t.property) using 1
    funext t
    exact (intervalIntegral.integral_of_le t.property.1).symm
  have hQc : ∀ᵐ ω ∂μ, Continuous (fun t =>
      X (min t (σ ω)) ω * Y (min t (σ ω)) ω - d.bracketDensityPrimitive c (min t (σ ω)) ω) :=
    hc.mono (fun ω hω => (((hXc ω).mul (hYc ω)).sub hω).comp (continuous_id.min continuous_const))
  have hXτ : StronglyAdapted ℱ (fun t ω => X (min t (τ ω)) ω) := by
    convert hXa.stoppedProcess hXc hτ using 1
    funext t ω
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hYτ : StronglyAdapted ℱ (fun t ω => Y (min t (τ ω)) ω) := by
    convert hYa.stoppedProcess hYc hτ using 1
    funext t ω
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hcmτ := d.stoppedBracketDensity_measurable c hcm τ (d.finite_stoppingTime_measurable ℱ τ hτ)
  have hFm (t : Icc (0 : ℝ) d.T) : Measurable (fun ω =>
      X (min t (τ ω)) ω * Y (min t (τ ω)) ω -
        d.bracketDensityPrimitive (d.stoppedBracketDensity c τ) t ω) :=
    (((hXτ t).mono (ℱ.le t)).measurable.mul ((hYτ t).mono (ℱ.le t)).measurable).sub
      (hcmτ.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t.val))).measurable
  have hh := d.ae_continuous_martingale_stopped_target hT μ ℱ _ hQ hQc τ hτ _ hFm
    (ae_of_all _ (fun ω t => by
      rw [stoppedBracketDensity_primitive, min_eq_left ((min_le_right _ _).trans (hle ω))]))
  rwa [hcomplete] at hh

/-- At every stop smaller than one of its certificate stops, a local
unit-clock integral is a genuine finite integral of the stopped conductor. -/
theorem IsContinuousLocalUnitClockItoIntegral.finite_at_smaller_stop
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W k : Icc (0 : ℝ) d.T → Ω → ℝ} {M : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    {σ : ℕ → Ω → Icc (0 : ℝ) d.T} {τ : Ω → Icc (0 : ℝ) d.T}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le k) M)
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ω, Continuous (W · ω))
    (hk : IsStronglyProgressive ℱ k)
    (hMs : d.LocalBracketIntegralOnStops hT.le μ ℱ W (d.progressiveRealExtension hT.le k)
      (fun _ _ => 1) σ M) (n : ℕ)
    (hσ : IsStoppingTime ℱ (fun ω => (σ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0 : ℝ) d.T))))
    (hle : ∀ ω, τ ω ≤ σ n ω) :
    d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ (fun t ω => W (min t (τ ω)) ω)
      (d.stoppedBracketDensity (fun _ _ => 1) τ) (d.progressiveRealExtension hT.le k)
      (fun t ω => M ω (min t (τ ω))) := by
  let A := fun (t : Icc (0 : ℝ) d.T) (_ : Ω) => t.val
  have hAe : ∀ᵐ ω ∂μ, ∀ t, A t ω = d.bracketDensityPrimitive (fun _ _ => 1) t ω := by
    apply ae_of_all
    intro ω t
    simp [A, bracketDensityPrimitive, t.property.1]
  obtain ⟨hWM, hW2, hθi, hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale
    hW.square_martingale hW.memLp_two hWc (σ n) hσ
  let Ms (ω : Ω) : C(Icc (0 : ℝ) d.T, ℝ) :=
    ⟨fun t => M ω (min t (σ n ω)), (M ω).continuous.comp (continuous_id.min continuous_const)⟩
  have hMsm : Measurable Ms :=
    ContinuousMap.measurable_iff_eval.2 (fun t =>
      (((hMs.integral_martingale n).stronglyAdapted t).mono (ℱ.le t)).measurable)
  have hp : d.LocalizedBracketIntegralPiece hT.le μ ℱ W (d.progressiveRealExtension hT.le k)
      (fun _ _ => 1) (σ n) Ms :=
    ⟨hWM, hW2, hθi, hWQ, hMsm, hMs.integral_martingale n, hMs.integral_property n,
      hMs.integral_compensator n⟩
  obtain ⟨N, hN⟩ := hp.exists_at_smaller_stop (hT := hT) (A := A) hcomplete hWc
    (fun _ => stronglyMeasurable_const) (fun _ => continuous_subtype_val) hAe hk
    measurable_const (fun _ _ => zero_le_one) hσ hτ hle
  have hEq := hI.eq_stopped_piece (hT := hT) hN hτ hW.martingale hW.square_martingale
    hW.memLp_two hWc hk
  exact hN.integral_property.congr_integral (fun t => hEq.mono (fun ω hω => (hω t).symm))

/-- Stopping a local integral inside an existing finite certificate preserves
the martingale property. -/
theorem LocalBracketIntegralOnStops.martingale_at_smaller_stop
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {k θ : ℝ → Ω → ℝ}
    {M : Ω → C(Icc (0 : ℝ) d.T, ℝ)} {σ : ℕ → Ω → Icc (0 : ℝ) d.T}
    (hM : d.LocalBracketIntegralOnStops hT.le μ ℱ W k θ σ M) (n : ℕ)
    {τ : Ω → Icc (0 : ℝ) d.T}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0 : ℝ) d.T))))
    (hle : ∀ ω, τ ω ≤ σ n ω) :
    Martingale (fun t ω => M ω (min t (τ ω))) ℱ μ := by
  have h := d.continuous_martingale_stopped hT μ ℱ _ (hM.integral_martingale n)
    (fun ω => (M ω).continuous.comp (continuous_id.min continuous_const)) τ hτ
  have he : (fun t ω => M ω (min (min t (τ ω)) (σ n ω))) =
      (fun t ω => M ω (min t (τ ω))) := by
    funext t ω
    rw [min_eq_left ((min_le_right _ _).trans (hle ω))]
  rwa [he] at h

end LSV.OriginalLSVCoefficientValues
