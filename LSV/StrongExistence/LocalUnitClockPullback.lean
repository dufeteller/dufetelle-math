/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.StoppedBracketPullback
import LSV.StrongExistence.BracketIntegralMartingale
import LSV.LocalizedUnitClockIntegralUniqueness
import LSV.FiniteHorizonBrownianMartingales

/-! Pullback of a complete local Itô certificate to the prescribed Brownian basis. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- An adapted, law-preserving pullback transports the genuine local Itô
integral against the same Brownian noise. The stopped martingale and
compensator identities are derived in the target filtration, from the
Brownian driver there and the transported finite-energy approximations. -/
theorem IsContinuousLocalUnitClockItoIntegral.pullback
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω')}
    {W U : Icc (0 : ℝ) d.T → Ω → ℝ} {J : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) J)
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U)
    (X : Ω' → Ω) (hX : Measurable X) (hLaw : HasLaw X μ ν)
    (hpast : ∀ t, Measurable[𝒢 t, ℱ t] X) (hcomplete : relativeCompletedFiltration ν 𝒢 = 𝒢)
    (V : Icc (0 : ℝ) d.T → Ω' → ℝ)
    (hV : FiniteHorizonBrownian d.T hT.le ν 𝒢 V) (hVc : ∀ ω, Continuous (V · ω))
    (hnoise : ∀ᵐ ω ∂ν, ∀ t, W t (X ω) = V t ω) :
    d.IsContinuousLocalUnitClockItoIntegral hT.le ν 𝒢 V
      (d.progressiveRealExtension hT.le (fun t ω => U t (X ω))) (J ∘ X) := by
  obtain ⟨σ, hσ, hmono, hend, hJs⟩ := hJ
  obtain ⟨hσ', hm', he', hJa, hi⟩ := hJs.pullback_integral_properties measurable_const
    hW hWc hσ hmono hend X hX hLaw hpast V hnoise
  let σ' (n : ℕ) (ω : Ω') := σ n (X ω)
  let U' (t : Icc (0 : ℝ) d.T) (ω : Ω') := U t (X ω)
  have hU' : IsStronglyProgressive 𝒢 U' := by
    intro t
    have hm : Measurable[(inferInstance : MeasurableSpace (Iic t)).prod (𝒢 t),
        (inferInstance : MeasurableSpace (Iic t)).prod (ℱ t)]
        (fun p : Iic t × Ω' => (p.1, X p.2)) :=
      measurable_fst.prodMk ((hpast t).comp measurable_snd)
    exact (hU t).comp_measurable hm
  have stoppedData (n : ℕ) := d.unitClock_stopped_driver_data hT ν 𝒢 V hV.martingale
    hV.square_martingale hV.memLp_two hVc (σ' n) (hσ' n)
  let : Nonempty (Icc (0 : ℝ) d.T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hAdapted (n : ℕ) : StronglyAdapted 𝒢
      (fun t ω => J (X ω) (min t (σ' n ω))) := by
    convert hJa.stoppedProcess (fun ω => (J (X ω)).continuous) (hσ' n) using 1
    funext t ω
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  refine ⟨σ', hσ', hm', he', ⟨hJs.measurable_integral.comp hX, hJa, ?_, hi, ?_⟩⟩
  · intro n
    exact (hi n).isMartingale (hT := hT) (stoppedData n).1 (stoppedData n).2.1 (hAdapted n)
  · intro n
    obtain ⟨hM, hM2, hθi, hQ⟩ := stoppedData n
    have hθm := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const (σ' n)
      (d.finite_stoppingTime_measurable 𝒢 (σ' n) (hσ' n))
    have hθn : ∀ᵐ w : Ω' × ℝ ∂ν.prod (volume.restrict (Ioc 0 d.T)),
        0 ≤ d.stoppedBracketDensity (fun _ _ => 1) (σ' n) w.2 w.1 :=
      ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => by norm_num) _)
    exact (hi n).martingaleCompensator (hT := hT) hcomplete hM hM2
      (fun ω => (hVc ω).comp (continuous_id.min continuous_const)) (hAdapted n)
      (fun ω => (J (X ω)).continuous.comp (continuous_id.min continuous_const)) hU'
      hθm hθi hθn hQ

end LSV.OriginalLSVCoefficientValues
