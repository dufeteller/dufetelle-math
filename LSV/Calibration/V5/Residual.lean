/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FactorFirstRotation
import LSV.LocalizedFiniteCrossCompensator
import LSV.LocalizedIntegralInitialValue
import LSV.LocalizedWeightedEnergyStops

/-!
# The residual after projection onto the retained Brownian driver
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LSV.Calibration.V5
open LSV.OriginalLSVCoefficientValues

/-- The gap may approach zero on every time interval. -/
theorem residual
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W B ρ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B)
    (hWc : ∀ ω, Continuous (W · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : IsStronglyProgressive ℱ ρ)
    (hgap : ∀ t ω, |ρ t ω| < 1)
    (hWB : Martingale (fun t ω => W t ω * B t ω -
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω) ℱ μ)
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ) :
    let θ := fun s ω => 1 - (d.progressiveRealExtension hT.le ρ s ω)^2
    ∃ N : Icc (0:ℝ) d.T → Ω → ℝ, Martingale N ℱ μ ∧ (∀ t, MemLp (N t) 2 μ) ∧
      (∀ ω, Continuous (N · ω)) ∧
      Martingale (fun t ω => (N t ω)^2 - d.bracketDensityPrimitive θ t ω) ℱ μ ∧
      Martingale (fun t ω => N t ω * W t ω - d.bracketDensityPrimitive θ t ω) ℱ μ ∧
      Martingale (fun t ω => N t ω * B t ω) ℱ μ := by
  intro θ
  let R := d.progressiveRealExtension hT.le ρ
  have hRm : Measurable (fun w : ℝ × Ω => R w.1 w.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ ρ hρ
  have hRb (s ω) : |R s ω| ≤ 1 := (hgap _ _).le
  have hRi : Integrable (fun w : Ω × ℝ => R w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    (integrable_const 1).mono' (hRm.comp measurable_swap).aestronglyMeasurable
      (ae_of_all _ (fun w => hRb w.2 w.1))
  have h1i : Integrable (fun _ : Ω × ℝ => (1 : ℝ)) (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    integrable_const 1
  have h1n : ∀ᵐ w ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ (1 : ℝ) :=
    ae_of_all _ (fun _ => zero_le_one)
  have hclock (t : Icc (0 : ℝ) d.T) (ω : Ω) :
      d.bracketDensityPrimitive (fun _ _ => 1) t ω = t.val := by
    simp [bracketDensityPrimitive, t.property.1]
  have hWQ : Martingale (fun t ω => (W t ω)^2 -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [hclock] using hW.square_martingale
  have hBQ : Martingale (fun t ω => (B t ω)^2 -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [hclock] using hB.square_martingale
  obtain ⟨C, hCm, hCM, hCI, hCQ⟩ := d.exists_variableBracket_integral_ae_continuous_driver
    hT μ ℱ B hB.martingale (fun _ _ => 1) measurable_const h1i h1n hBQ hB.memLp_two
    (ae_of_all _ hBc) ρ hρ 1 zero_le_one (fun t ω => (hgap t ω).le)
  rw [hcomplete] at hCM hCI hCQ
  let C' := fun t ω => C ω t
  have hBI : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ B (fun _ _ => 1)
      (d.progressiveRealExtension hT.le (fun _ _ => 1)) B :=
    d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ B _ hB.memLp_two hB.zero_ae
  have hBB : Martingale (fun t ω => B t ω * B t ω -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [pow_two] using hBQ
  have hCB := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ B B
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) hB.martingale hB.martingale
    measurable_const measurable_const measurable_const h1i h1i h1i h1n h1n hBQ hBQ hBB
    hB.memLp_two hB.memLp_two ρ (fun _ _ => 1) C' B hρ (fun _ => stronglyMeasurable_const)
    1 1 zero_le_one zero_le_one (fun t ω => (hgap t ω).le) (fun _ _ => by norm_num) hCI hBI hCM hB.martingale
  have hWI : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W (fun _ _ => 1)
      (d.progressiveRealExtension hT.le (fun _ _ => 1)) W :=
    d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ W _ hW.memLp_two hW.zero_ae
  have hBW : Martingale (fun t ω => B t ω * W t ω - d.bracketDensityPrimitive R t ω) ℱ μ := by
    convert hWB using 1
    funext t ω
    rw [mul_comm (B t ω)]
  have hCW := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ B W
    (fun _ _ => 1) (fun _ _ => 1) R hB.martingale hW.martingale
    measurable_const measurable_const hRm h1i h1i hRi h1n h1n hBQ hWQ hBW
    hB.memLp_two hW.memLp_two ρ (fun _ _ => 1) C' W hρ (fun _ => stronglyMeasurable_const)
    1 1 zero_le_one zero_le_one (fun t ω => (hgap t ω).le) (fun _ _ => by norm_num) hCI hWI hCM hW.martingale
  rw [hcomplete] at hCB hCW
  let N := W - C'
  have he (t : Icc (0:ℝ) d.T) (ω : Ω) :
      d.bracketDensityPrimitive θ t ω =
        t.val - ∫ s in Ioc 0 t.val, (R s ω)^2 := by
    have hm : Measurable (fun s => (R s ω)^2) :=
      (hRm.comp (measurable_id.prodMk measurable_const)).pow_const _
    have hi : IntegrableOn (fun s => (R s ω)^2) (Ioc 0 t.val) := by
      refine (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs,abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hRb s ω) 2
    exact (integral_sub (integrable_const 1) hi).trans (congrArg (· - _) (hclock t ω))
  refine ⟨N,hW.martingale.sub hCM,fun t => (hW.memLp_two t).sub (hCI.integral_memLp t),
    fun ω => (hWc ω).sub (C ω).continuous,?_,?_,?_⟩
  · convert (hW.square_martingale.add hCQ).sub (hCW.smul (2:ℝ)) using 1
    funext t ω
    rw [he]
    simp only [N,C',Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      progressiveRealExtension,mul_one,R,← sq]
    ring
  · convert hW.square_martingale.sub hCW using 1
    funext t ω
    rw [he]
    simp only [N,C',Pi.sub_apply,progressiveRealExtension,mul_one,R,← sq]
    ring
  convert hWB.sub hCB using 1
  funext t ω
  simp only [N,C',Pi.sub_apply,progressiveRealExtension,mul_one,bracketDensityPrimitive]
  ring

end LSV.Calibration.V5
