/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedIntegralInverseFinite
import LSV.StrongExistence.BracketIntegralMartingale

/-! Identification of a transformed martingale against the original driver
using its actual diagonal and mixed compensators. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues

/-- If the compensators of a centered price and its log martingale have
exactly the densities from the exponential transformation, the price is the
actual integral against the original driver with the scaled coefficient.
The inverse local-volatility integral is used on the same stopped space. -/
theorem finiteBracketIntegral_of_scaled_compensators
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (W M S k e : Icc (0 : ℝ) d.T → Ω → ℝ) (θ : ℝ → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hM : Martingale M ℱ μ) (hS : Martingale S ℱ μ)
    (hWc : ∀ ω, Continuous (W · ω)) (hMc : ∀ ω, Continuous (M · ω))
    (hSc : ∀ ω, Continuous (S · ω)) (hW0 : W ⊥ =ᵐ[μ] 0) (hS0 : S ⊥ =ᵐ[μ] 0)
    (hW2 : ∀ t, MemLp (W t) 2 μ) (hS2 : ∀ t, MemLp (S t) 2 μ)
    (hk : IsStronglyProgressive ℱ k) (he : IsStronglyProgressive ℱ e)
    (hkn : ∀ t ω, k t ω ≠ 0)
    (hθm : Measurable (fun w : ℝ × Ω => θ w.1 w.2))
    (hθi : Integrable (fun w : Ω × ℝ => θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1)
    (hWQ : Martingale (fun t ω => (W t ω)^2 - d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hMI : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ (d.progressiveRealExtension hT.le k) M)
    (hE : Integrable (fun w : Ω × ℝ =>
      (d.progressiveRealExtension hT.le (fun t ω => e t ω * k t ω) w.2 w.1)^2 * θ w.2 w.1)
        (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hSQ : Martingale (fun t ω => (S t ω)^2 - d.bracketDensityPrimitive
      (fun r u => (d.progressiveRealExtension hT.le (fun t ω => e t ω * k t ω) r u)^2 * θ r u) t ω) ℱ μ)
    (hSMQ : Martingale (fun t ω => S t ω * M t ω - d.bracketDensityPrimitive
      (fun r u => d.progressiveRealExtension hT.le e r u *
        (d.progressiveRealExtension hT.le k r u)^2 * θ r u) t ω) ℱ μ) :
    d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ
      (d.progressiveRealExtension hT.le (fun t ω => e t ω * k t ω)) S := by
  let F := d.progressiveRealExtension hT.le k
  let G := d.progressiveRealExtension hT.le e
  let E := d.progressiveRealExtension hT.le (fun t ω => e t ω * k t ω)
  let α := fun r u => (E r u)^2 * θ r u
  let β := fun r u => (F r u)^2 * θ r u
  let c := fun r u => G r u * (F r u)^2 * θ r u
  let γ := fun r u => E r u * θ r u
  let ik := fun t ω => (k t ω)⁻¹
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  have hi : IsStronglyProgressive ℱ ik := fun t => (hk t).measurable.inv.stronglyMeasurable
  have heK : IsStronglyProgressive ℱ (fun t ω => e t ω * k t ω) := fun t => (he t).mul (hk t)
  have hFm := d.progressiveRealExtension_measurable hT.le ℱ k hk
  have hGm := d.progressiveRealExtension_measurable hT.le ℱ e he
  have hEm := d.progressiveRealExtension_measurable hT.le ℱ _ heK
  have hαm : Measurable (fun w : ℝ × Ω => α w.1 w.2) := (hEm.pow_const 2).mul hθm
  have hβm : Measurable (fun w : ℝ × Ω => β w.1 w.2) := (hFm.pow_const 2).mul hθm
  have hcm : Measurable (fun w : ℝ × Ω => c w.1 w.2) := (hGm.mul (hFm.pow_const 2)).mul hθm
  have hγm : Measurable (fun w : ℝ × Ω => γ w.1 w.2) := hEm.mul hθm
  have hβi := d.bracketEnergy_memLp_integrable_square μ θ F hθm hθn hMI.integrand_memLp
  have hαn : ∀ᵐ w : Ω × ℝ ∂ν, 0 ≤ α w.2 w.1 :=
    hθn.mono (fun _ hw => mul_nonneg (sq_nonneg _) hw)
  have hβn : ∀ᵐ w : Ω × ℝ ∂ν, 0 ≤ β w.2 w.1 :=
    hθn.mono (fun _ hw => mul_nonneg (sq_nonneg _) hw)
  have hPSD : ∀ᵐ w : Ω × ℝ ∂ν,
      0 ≤ α w.2 w.1 ∧ 0 ≤ β w.2 w.1 ∧ (c w.2 w.1)^2 ≤ α w.2 w.1 * β w.2 w.1 := by
    filter_upwards [hαn, hβn] with w h₁ h₂
    exact ⟨h₁, h₂, le_of_eq (by change (G w.2 w.1 * (F w.2 w.1)^2 * θ w.2 w.1)^2 =
      (G w.2 w.1 * F w.2 w.1)^2 * θ w.2 w.1 * ((F w.2 w.1)^2 * θ w.2 w.1); ring)⟩
  have hMQ := hMI.martingaleCompensator (hT := hT) hcomplete hW hW2 hWc
    hM.stronglyAdapted hMc hk hθm hθi hθn hWQ
  have hWI := d.finiteBracketIntegral_inverse hT μ ℱ W M θ hW hM hWc hMc hW0 hW2
    hθm hθi hθn hWQ k ik hk hi (fun t ω => mul_inv_cancel₀ (hkn t ω)) hMI
  rw [hcomplete] at hWI
  have hSI := d.unitField_isFiniteBracketEnergyIntegral hT μ ℱ S α hS.stronglyAdapted hS2 hS0 hE
  have hWSc := (d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ S M α β c
    hS hM hαm hβm hcm hE hβi hPSD hSQ hMQ hSMQ hS2 hMI.integral_memLp hSc hMc
    (fun _ _ => 1) ik S W (fun _ => stronglyMeasurable_const) hi hSI hWI hS hW).2
  rw [hcomplete] at hWSc
  have hcmul (r ω) : d.progressiveRealExtension hT.le ik r ω * c r ω = γ r ω := by
    change (F r ω)⁻¹ * (G r ω * (F r ω)^2 * θ r ω) = G r ω * F r ω * θ r ω
    have hn : F r ω ≠ 0 := hkn _ _
    field_simp
  have hWSQ : Martingale (fun t ω => S t ω * W t ω - d.bracketDensityPrimitive γ t ω) ℱ μ := by
    change Martingale (fun t ω => S t ω * W t ω -
      ∫ r in Ioc 0 t.val, (1 : ℝ) * d.progressiveRealExtension hT.le ik r ω * c r ω) ℱ μ at hWSc
    simpa only [one_mul, hcmul, bracketDensityPrimitive] using hWSc
  have hPSD' : ∀ᵐ w : Ω × ℝ ∂ν,
      0 ≤ α w.2 w.1 ∧ 0 ≤ θ w.2 w.1 ∧ (γ w.2 w.1)^2 ≤ α w.2 w.1 * θ w.2 w.1 := by
    filter_upwards [hαn, hθn] with w h₁ h₂
    exact ⟨h₁, h₂, le_of_eq (by dsimp only [α, γ]; ring)⟩
  obtain ⟨J, -, hJM, hJI, hJQ, -⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ W hW θ hθm hθi hθn hWQ hW2 (ae_of_all _ hWc) _ heK
    (d.bracketEnergy_memLp_of_integrable_square μ θ E hθm hEm hθn hE)
  rw [hcomplete] at hJM hJI hJQ
  have hSJ := (d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ S W α θ γ
    hS hW hαm hθm hγm hE hθi hPSD' hSQ hWQ hWSQ hS2 hW2 hSc hWc
    (fun _ _ => 1) _ S (fun t ω => J ω t) (fun _ => stronglyMeasurable_const) heK hSI hJI hS hJM).2
  rw [hcomplete] at hSJ
  have hSJQ : Martingale (fun t ω => S t ω * J ω t - d.bracketDensityPrimitive α t ω) ℱ μ := by
    change Martingale (fun t ω => S t ω * J ω t -
      ∫ r in Ioc 0 t.val, (1 : ℝ) * E r ω * γ r ω) ℱ μ at hSJ
    have hh (r ω) : E r ω * γ r ω = α r ω := by dsimp only [α, γ]; ring
    simpa only [one_mul, hh, bracketDensityPrimitive] using hSJ
  have hEq := martingales_eq_of_common_compensator μ ℱ S (fun t ω => J ω t)
    (d.bracketDensityPrimitive α) hSQ hJQ hSJQ (hS0.trans hJI.initial_zero.symm)
    (ae_of_all _ hSc) (ae_of_all _ (fun ω => (J ω).continuous))
  exact hJI.congr_integral (fun t => hEq.mono (fun _ h => (h t).symm))

end LSV.OriginalLSVCoefficientValues
