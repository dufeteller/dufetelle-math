/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Residual

/-!
# Orthogonalization with only pointwise strict correlation
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LSV.Calibration.V5
open LSV.OriginalLSVCoefficientValues

/-- Normalize the residual in its own bracket measure. The possibly
unbounded integrand has energy exactly one per unit of physical time. -/
theorem pointwise_rotation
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
    ∃ V : Ω → C(Icc (0:ℝ) d.T,ℝ), Measurable V ∧
      let U := fun t ω => V ω t
      FiniteHorizonBrownian d.T hT.le μ ℱ U ∧
      Martingale (fun t ω => B t ω * U t ω) ℱ μ ∧
      Martingale (fun t ω => W t ω * U t ω - d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun t ω => Real.sqrt (1 - (ρ t ω)^2))) t ω) ℱ μ ∧
      ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let X := fun ω => (B t ω - B s ω, U t ω - U s ω)
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
          HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ := by
  obtain ⟨N,hN,hN2,hNc,hNQ,hNW,hNB⟩ :=
    residual d hT μ ℱ W B ρ hW hB hWc hBc hρ hgap hWB hcomplete
  let R := d.progressiveRealExtension hT.le ρ
  let θ := fun s ω => 1 - (R s ω)^2
  let J := fun t ω => (Real.sqrt (1 - (ρ t ω)^2))⁻¹
  let F := d.progressiveRealExtension hT.le J
  have hJ : IsStronglyProgressive ℱ J := by
    intro t
    have hm : Measurable (fun x : ℝ => (Real.sqrt (1 - x^2))⁻¹) := by fun_prop
    exact (hm.comp (hρ t).measurable).stronglyMeasurable
  have hRm : Measurable (fun w : ℝ × Ω => R w.1 w.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ ρ hρ
  have hm : Measurable (fun w : ℝ × Ω => θ w.1 w.2) :=
    measurable_const.sub (hRm.pow_const 2)
  have he (s : ℝ) (ω : Ω) : θ s ω ∈ Ioc 0 1 := by
    have h : |R s ω| < 1 := hgap _ _
    exact ⟨sub_pos.mpr (by nlinarith [abs_lt.mp h |>.1,abs_lt.mp h |>.2] : (R s ω)^2 < 1),
      sub_le_self _ (sq_nonneg _)⟩
  have hi : Integrable (fun w : Ω × ℝ => θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    (integrable_const 1).mono_nonneg (hm.comp measurable_swap).aestronglyMeasurable
      (ae_of_all _ fun _ => (he _ _).1.le) (ae_of_all _ fun _ => (he _ _).2)
  have hF (s : ℝ) (ω : Ω) : F s ω ^2 * θ s ω = 1 := by
    change (Real.sqrt (θ s ω))⁻¹ ^ 2 * θ s ω = 1
    rw [inv_pow,Real.sq_sqrt (he s ω).1.le,inv_mul_cancel₀ (he s ω).1.ne']
  have hn : ∀ᵐ w ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1 :=
    ae_of_all _ fun _ => (he _ _).1.le
  have hE := d.bracketEnergy_memLp_of_integrable_square μ θ F hm
    (d.progressiveRealExtension_measurable hT.le ℱ _ hJ) hn
    ((integrable_const 1).congr (ae_of_all _ fun w => (hF w.2 w.1).symm))
  obtain ⟨V,hVm,hVM,hVI⟩ := d.progressive_exists_continuous_finiteBracketEnergy_integral
    hT μ ℱ N hN θ hm hi hn hNQ hN2 (ae_of_all _ hNc) J hJ hE
  rw [hcomplete] at hVM hVI
  let U := fun t ω => V ω t
  have hUc (ω) : Continuous (U · ω) := (V ω).continuous
  have hU0 : U ⊥ =ᵐ[μ] 0 := hVI.initial_zero
  have h1i : Integrable (fun _ : Ω × ℝ => (1 : ℝ)) (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    integrable_const 1
  have hclock (t : Icc (0 : ℝ) d.T) (ω : Ω) :
      d.bracketDensityPrimitive (fun _ _ => 1) t ω = t.val := by
    simp [bracketDensityPrimitive, t.property.1]
  have hWQ : Martingale (fun t ω => (W t ω)^2 -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [hclock] using hW.square_martingale
  have hBQ : Martingale (fun t ω => (B t ω)^2 -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [hclock] using hB.square_martingale
  have hNN : Martingale (fun t ω => N t ω * N t ω - d.bracketDensityPrimitive θ t ω) ℱ μ := by
    simpa only [sq,θ,R] using hNQ
  have hUU := (d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ N N θ θ θ hN hN
    hm hm hm hi hi (ae_of_all _ fun w => ⟨(he _ _).1.le,(he _ _).1.le,le_of_eq (sq _)⟩)
    hNQ hNQ hNN hN2 hN2 hNc hNc J J U U hJ hJ hVI hVI hVM hVM).2
  have hWI := (d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ W
    (fun _ _ => 1) hW.memLp_two hW.zero_ae).toFinite hW.stronglyAdapted h1i
  have hBI := (d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ B
    (fun _ _ => 1) hB.memLp_two hB.zero_ae).toFinite hB.stronglyAdapted h1i
  have hUW := (d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ N W θ
    (fun _ _ => 1) θ hN hW.martingale hm measurable_const hm hi h1i
    (ae_of_all _ fun w => ⟨(he _ _).1.le,zero_le_one,by
      rw [sq]; exact mul_le_mul_of_nonneg_left (he _ _).2 (he _ _).1.le⟩)
    hNQ hWQ hNW hN2 hW.memLp_two hNc hWc J (fun _ _ => 1) U W hJ
    (fun _ => stronglyMeasurable_const) hVI hWI hVM hW.martingale).2
  have hNB' : Martingale (fun t ω => N t ω * B t ω -
      d.bracketDensityPrimitive (fun _ _ => 0) t ω) ℱ μ := by
    simpa only [bracketDensityPrimitive,integral_zero,sub_zero] using hNB
  have hUB := (d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ N B θ
    (fun _ _ => 1) (fun _ _ => 0) hN hB.martingale hm measurable_const measurable_const hi h1i
    (ae_of_all _ fun w => ⟨(he _ _).1.le,zero_le_one,by
      rw [zero_pow (by decide : 2 ≠ 0),mul_one]; exact (he _ _).1.le⟩)
    hNQ hBQ hNB' hN2 hB.memLp_two hNc hBc J (fun _ _ => 1) U B hJ
    (fun _ => stronglyMeasurable_const) hVI hBI hVM hB.martingale).2
  rw [hcomplete] at hUU hUW hUB
  have hUQ : Martingale (fun t ω => (U t ω)^2 - t.val) ℱ μ := by
    convert hUU using 1
    funext t ω
    rw [sq]
    congr 1
    exact (hclock t ω).symm.trans (integral_congr_ae (ae_of_all _ fun s => by
      simpa only [sq,F] using (hF s ω).symm))
  have hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ := by
    simpa only [mul_zero,integral_zero,sub_zero,mul_comm (U _ _) (B _ _)] using hUB
  refine ⟨V,hVm,d.finiteHorizonBrownian_of_continuous_unit_clock hT μ ℱ U hVM hUc hU0 hUQ,
    hBU,?_,d.orthogonal_unit_clock_vector_increment hT μ ℱ B U hB.martingale hVM hBc hUc
      hB.zero_ae hU0 hB.square_martingale hUQ hBU⟩
  convert hUW using 1
  funext t ω
  rw [mul_comm (W t ω)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change Real.sqrt (θ s ω) = (Real.sqrt (θ s ω))⁻¹ * 1 * θ s ω
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (he s ω).1).ne'
  rw [← sq,Real.sq_sqrt (he s ω).1.le,mul_one,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (he s ω).1).ne']

end LSV.Calibration.V5
