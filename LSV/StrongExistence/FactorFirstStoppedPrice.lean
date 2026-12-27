/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedFiniteCrossCompensator
import LSV.LocalizedUnitClockIntegralUniqueness
import LSV.FiniteHorizonBrownianMartingales
import LSV.StrongExistence.BracketIntegralDecomposition
import LSV.StrongExistence.StoppedCrossCompensator

/-! Splitting the original price integral into the two rotated coordinates
on any stop of its actual local integral certificate. -/

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV.OriginalLSVCoefficientValues

/-- On a common finite-energy stop, the given integral of `k` against `W`
equals the sum of the actual integrals of `kρ` against `B` and
`k√(1-ρ²)` against `U`. The two new integrals are constructed. -/
theorem factor_first_stopped_price
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (W B U k ρ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B)
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hWc : ∀ ω, Continuous (W · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hUc : ∀ ω, Continuous (U · ω)) (hk : IsStronglyProgressive ℱ k)
    (hρ : IsStronglyProgressive ℱ ρ) (hr : ∀ t ω, |ρ t ω| ≤ 1)
    (hWB : Martingale (fun t ω => W t ω * B t ω -
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω) ℱ μ)
    (hWU : Martingale (fun t ω => W t ω * U t ω - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun t ω => Real.sqrt (1 - (ρ t ω)^2))) t ω) ℱ μ)
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0 : ℝ) d.T))))
    (I : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hI : d.LocalizedBracketIntegralPiece hT.le μ ℱ W
      (d.progressiveRealExtension hT.le k) (fun _ _ => 1) τ I) :
    ∃ J K : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.LocalizedBracketIntegralPiece hT.le μ ℱ B
        (d.progressiveRealExtension hT.le (fun t ω => k t ω * ρ t ω)) (fun _ _ => 1) τ J ∧
      d.LocalizedBracketIntegralPiece hT.le μ ℱ U
        (d.progressiveRealExtension hT.le (fun t ω => k t ω * Real.sqrt (1 - (ρ t ω)^2)))
        (fun _ _ => 1) τ K ∧
      ∀ᵐ ω ∂μ, ∀ t, I ω t = J ω t + K ω t := by
  let g := fun t ω => Real.sqrt (1 - (ρ t ω)^2)
  let v := fun t ω => k t ω * ρ t ω
  let z := fun t ω => k t ω * g t ω
  let F := d.progressiveRealExtension hT.le k
  let R := d.progressiveRealExtension hT.le ρ
  let S := d.progressiveRealExtension hT.le g
  let V := d.progressiveRealExtension hT.le v
  let Z := d.progressiveRealExtension hT.le z
  let θ := d.stoppedBracketDensity (fun _ _ => 1) τ
  let cR := d.stoppedBracketDensity R τ
  let cS := d.stoppedBracketDensity S τ
  let Ws := fun t ω => W (min t (τ ω)) ω
  let Bs := fun t ω => B (min t (τ ω)) ω
  let Us := fun t ω => U (min t (τ ω)) ω
  let Is := fun t ω => I ω t
  have hgs (t ω) : (ρ t ω)^2 + (g t ω)^2 = 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hr t ω) 2
    rw [sq_abs, one_pow] at hh
    dsimp only [g]
    rw [Real.sq_sqrt (sub_nonneg.mpr hh)]
    ring
  have hρ2 (s ω) : (R s ω)^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hr (scalarTimeClamp d.T hT.le s) ω) 2
    rw [sq_abs, one_pow] at hh
    exact hh
  have hS2 (s ω) : (S s ω)^2 ≤ 1 := by
    have hh := hgs (scalarTimeClamp d.T hT.le s) ω
    change (R s ω)^2 + (S s ω)^2 = 1 at hh
    linarith only [hh, sq_nonneg (R s ω)]
  have hg : IsStronglyProgressive ℱ g := by
    intro t
    have hm : Measurable (fun x : ℝ => Real.sqrt (1 - x^2)) := by fun_prop
    exact (hm.comp (hρ t).measurable).stronglyMeasurable
  have hv : IsStronglyProgressive ℱ v := fun t => (hk t).mul (hρ t)
  have hz : IsStronglyProgressive ℱ z := fun t => (hk t).mul (hg t)
  have hRm := d.progressiveRealExtension_measurable hT.le ℱ ρ hρ
  have hSm := d.progressiveRealExtension_measurable hT.le ℱ g hg
  have hVm := d.progressiveRealExtension_measurable hT.le ℱ v hv
  have hZm := d.progressiveRealExtension_measurable hT.le ℱ z hz
  have hτm := d.finite_stoppingTime_measurable ℱ τ hτ
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const τ hτm
  have hcRm := d.stoppedBracketDensity_measurable R hRm τ hτm
  have hcSm := d.stoppedBracketDensity_measurable S hSm τ hτm
  have hθn (s ω) : 0 ≤ θ s ω := indicator_nonneg (fun _ _ => zero_le_one) _
  have hθae : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1 :=
    ae_of_all _ (fun w => hθn w.2 w.1)
  have hcR (s ω) : cR s ω = θ s ω * R s ω := by
    classical
    by_cases h : s ∈ Iic (τ ω).val <;> simp [cR, θ, stoppedBracketDensity, h]
  have hcS (s ω) : cS s ω = θ s ω * S s ω := by
    classical
    by_cases h : s ∈ Iic (τ ω).val <;> simp [cS, θ, stoppedBracketDensity, h]
  have hlocal (f : ℝ → Ω → ℝ) (hf : Measurable (fun w : ℝ × Ω => f w.1 w.2))
      (hb : ∀ s ω, (f s ω)^2 ≤ 1) (ω : Ω) : IntegrableOn (f · ω) (Ioc 0 d.T) := by
    have hm : Measurable (f · ω) := hf.comp (measurable_id.prodMk measurable_const)
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun s => by rw [Real.norm_eq_abs]; exact (sq_le_one_iff_abs_le_one _).1 (hb s ω))
  obtain ⟨hWM, hW2, hθi, hWQ⟩ :=
    d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale hW.square_martingale hW.memLp_two hWc τ hτ
  obtain ⟨hBM, hB2, -, hBQ⟩ :=
    d.unitClock_stopped_driver_data hT μ ℱ B hB.martingale hB.square_martingale hB.memLp_two hBc τ hτ
  obtain ⟨hUM, hU2, -, hUQ⟩ :=
    d.unitClock_stopped_driver_data hT μ ℱ U hU.martingale hU.square_martingale hU.memLp_two hUc τ hτ
  have hWBs := d.continuous_cross_compensator_stopped hT μ ℱ W B R
    hWc hBc (hlocal R hRm hρ2) hWB τ hτ
  have hWUs := d.continuous_cross_compensator_stopped hT μ ℱ W U S
    hWc hUc (hlocal S hSm hS2) hWU τ hτ
  have hBUs : Martingale (fun t ω => Bs t ω * Us t ω -
      d.bracketDensityPrimitive (fun _ _ => 0) t ω) ℱ μ := by
    simpa [bracketDensityPrimitive, Bs, Us] using
      d.continuous_martingale_stopped hT μ ℱ _ hBU (fun ω => (hBc ω).mul (hUc ω)) τ hτ
  have hWsc (ω) : Continuous (Ws · ω) := (hWc ω).comp (continuous_id.min continuous_const)
  have hBsc (ω) : Continuous (Bs · ω) := (hBc ω).comp (continuous_id.min continuous_const)
  have hUsc (ω) : Continuous (Us · ω) := (hUc ω).comp (continuous_id.min continuous_const)
  have hFi := d.bracketEnergy_memLp_integrable_square μ θ F hθm hθae hI.integral_property.integrand_memLp
  have hweighted (f : ℝ → Ω → ℝ) (hf : Measurable (fun w : ℝ × Ω => f w.1 w.2))
      (hb : ∀ s ω, (f s ω)^2 ≤ (F s ω)^2) :
      Integrable (fun w : Ω × ℝ => (f w.2 w.1)^2 * θ w.2 w.1)
        (μ.prod (volume.restrict (Ioc 0 d.T))) := by
    apply hFi.mono' (((hf.pow_const 2).mul hθm).comp measurable_swap).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      change ‖(f w.2 w.1)^2 * θ w.2 w.1‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hθn _ _))]
      exact mul_le_mul_of_nonneg_right (hb _ _) (hθn _ _)
  have hVi := hweighted V hVm (fun s ω => by
    change (F s ω * R s ω)^2 ≤ (F s ω)^2
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (hρ2 _ _))
  have hZi := hweighted Z hZm (fun s ω => by
    change (F s ω * S s ω)^2 ≤ (F s ω)^2
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (hS2 _ _))
  obtain ⟨J, hJm, hJM, hJI, hJQ, -⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ Bs hBM θ hθm hθi hθae hBQ hB2 (ae_of_all _ hBsc) v hv
    (d.bracketEnergy_memLp_of_integrable_square μ θ V hθm hVm hθae hVi)
  obtain ⟨K, hKm, hKM, hKI, hKQ, -⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ Us hUM θ hθm hθi hθae hUQ hU2 (ae_of_all _ hUsc) z hz
    (d.bracketEnergy_memLp_of_integrable_square μ θ Z hθm hZm hθae hZi)
  rw [hcomplete] at hJM hJI hJQ hKM hKI hKQ
  let Js := fun t ω => J ω t
  let Ks := fun t ω => K ω t
  have hPSD (c f : ℝ → Ω → ℝ) (hc : ∀ s ω, c s ω = θ s ω * f s ω)
      (hf : ∀ s ω, (f s ω)^2 ≤ 1) :
      ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
        0 ≤ θ w.2 w.1 ∧ 0 ≤ θ w.2 w.1 ∧ (c w.2 w.1)^2 ≤ θ w.2 w.1 * θ w.2 w.1 := by
    apply ae_of_all
    intro w
    refine ⟨hθn _ _, hθn _ _, ?_⟩
    rw [hc, mul_pow, ← pow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) (hf _ _)
  have hPSD0 := hPSD (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => (mul_zero _).symm)
    (fun _ _ => by norm_num)
  obtain ⟨hIJi, hIJQ⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ
    Ws Bs θ θ cR hWM hBM hθm hθm hcRm hθi hθi (hPSD cR R hcR hρ2)
    hWQ hBQ hWBs hW2 hB2 hWsc hBsc k v Is Js hk hv hI.integral_property hJI hI.integral_martingale hJM
  obtain ⟨hIKi, hIKQ⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ
    Ws Us θ θ cS hWM hUM hθm hθm hcSm hθi hθi (hPSD cS S hcS hS2)
    hWQ hUQ hWUs hW2 hU2 hWsc hUsc k z Is Ks hk hz hI.integral_property hKI hI.integral_martingale hKM
  obtain ⟨hJKi, hJKQ⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ
    Bs Us θ θ (fun _ _ => 0) hBM hUM hθm hθm measurable_const hθi hθi hPSD0
    hBQ hUQ hBUs hB2 hU2 hBsc hUsc v z Js Ks hv hz hJI hKI hJM hKM
  rw [hcomplete] at hIJQ hIKQ hJKQ
  refine ⟨J, K, ⟨hBM, hB2, hθi, hBQ, hJm, hJM, hJI, hJQ⟩,
    ⟨hUM, hU2, hθi, hUQ, hKm, hKM, hKI, hKQ⟩, ?_⟩
  apply d.eq_sum_of_bracket_densities μ ℱ Is Js Ks
    (fun s ω => (F s ω)^2 * θ s ω) (fun s ω => (V s ω)^2 * θ s ω)
    (fun s ω => (Z s ω)^2 * θ s ω) (fun s ω => F s ω * V s ω * cR s ω)
    (fun s ω => F s ω * Z s ω * cS s ω) (fun s ω => V s ω * Z s ω * 0)
    hI.integral_martingale hJM hKM (fun ω => (I ω).continuous) (fun ω => (J ω).continuous)
    (fun ω => (K ω).continuous) hI.integral_property.initial_zero hJI.initial_zero hKI.initial_zero
    hI.integral_compensator hJQ hKQ hIJQ hIKQ hJKQ
  · filter_upwards [hFi.prod_right_ae, hVi.prod_right_ae, hZi.prod_right_ae,
      hIJi.prod_right_ae, hIKi.prod_right_ae, hJKi.prod_right_ae] with ω hi hj hk hij hik hjk
    intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hi, hj, hk, hij, hik, hjk]
  · apply ae_of_all
    intro ω
    apply ae_of_all
    intro s
    rw [hcR, hcS]
    change (F s ω)^2 * θ s ω + (F s ω * R s ω)^2 * θ s ω + (F s ω * S s ω)^2 * θ s ω -
      2 * (F s ω * (F s ω * R s ω) * (θ s ω * R s ω)) -
      2 * (F s ω * (F s ω * S s ω) * (θ s ω * S s ω)) +
      2 * ((F s ω * R s ω) * (F s ω * S s ω) * 0) = 0
    have hh : (R s ω)^2 + (S s ω)^2 = 1 := hgs (scalarTimeClamp d.T hT.le s) ω
    linear_combination -(F s ω)^2 * θ s ω * hh

end LSV.OriginalLSVCoefficientValues
