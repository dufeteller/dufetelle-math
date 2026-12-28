/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedFiniteCrossCompensator

import LSV.LocalizedVariableBracketFiniteCompensator
/-! Bounded progressive multipliers on one actual variable-bracket driver. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

/-- An actual finite-energy variable-bracket integral accepts a bounded
progressive multiplier. Its new quadratic and mixed compensators use the
same density as the original driver. -/
theorem IsFiniteBracketEnergyItoIntegral.exists_bounded_multiplier_with_compensators
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    {W U J : Icc (0 : ℝ) d.T → Ω → ℝ} {θ : ℝ → Ω → ℝ}
    (hW : Martingale W ℱ μ) (hWc : ∀ w, Continuous (W · w)) (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (hθm : Measurable (Function.uncurry θ))
    (hθi : Integrable (fun w : Ω × ℝ => θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1)
    (hWq : Martingale (fun t w => (W t w)^2-d.bracketDensityPrimitive θ t w) ℱ μ)
    (hU : IsStronglyProgressive ℱ U) (hJm : Martingale J ℱ μ)
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ (d.progressiveRealExtension hT.le U) J)
    (G : Icc (0 : ℝ) d.T → Ω → ℝ) (hG : IsStronglyProgressive ℱ G)
    {C : ℝ} (hC : ∀ w t, |G t w| ≤ C) :
    let g := d.progressiveRealExtension hT.le G
    let q := fun r w => (d.progressiveRealExtension hT.le U r w)^2*θ r w
    ∃ K : Ω → C(Icc (0 : ℝ) d.T,ℝ), Measurable K ∧
      Martingale (fun t w => K w t) ℱ μ ∧
      d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ
        (d.progressiveRealExtension hT.le (fun t w => G t w*U t w)) (fun t w => K w t) ∧
      Martingale (fun t w => (K w t)^2-∫ r in Ioc 0 t.val,(g r w)^2*q r w) ℱ μ ∧
      Martingale (fun t w => J t w*K w t-∫ r in Ioc 0 t.val,g r w*q r w) ℱ μ := by
  intro g q
  let P (t : Icc (0 : ℝ) d.T) (w : Ω) := G t w*U t w
  have hP : IsStronglyProgressive ℱ P := hG.mul hU
  have hE : MemLp (fun w : Ω × ℝ => d.progressiveRealExtension hT.le P w.2 w.1) 2
      (d.bracketEnergyMeasure μ θ) := by
    refine (hJ.integrand_memLp.norm.const_mul C).mono'
      ((d.progressiveRealExtension_measurable hT.le ℱ _ hP).comp measurable_swap).aestronglyMeasurable ?_
    apply ae_of_all _
    intro w
    simp only [P,progressiveRealExtension,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)
  obtain ⟨K,hKm,hKM,hKI,hKQ,_⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ W hW θ hθm hθi hθn hWq hW₂ (ae_of_all _ hWc) P hP hE
  rw [hc] at hKM hKI hKQ
  have hPos : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      0 ≤ θ w.2 w.1 ∧ 0 ≤ θ w.2 w.1 ∧ (θ w.2 w.1)^2 ≤ θ w.2 w.1*θ w.2 w.1 :=
    hθn.mono (fun _ hw => ⟨hw,hw,by rw [pow_two]⟩)
  obtain ⟨_,hJK⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ W W θ θ θ
    hW hW hθm hθm hθm hθi hθi hPos hWq hWq (by simpa only [pow_two] using hWq)
    hW₂ hW₂ hWc hWc U P J (fun t w => K w t) hU hP hJ hKI hJm hKM
  rw [hc] at hJK
  have hQS (r : ℝ) (w : Ω) :
      (d.progressiveRealExtension hT.le P r w)^2*θ r w = (g r w)^2*q r w := by
    simp only [g,q,P,progressiveRealExtension,mul_pow,mul_assoc]
  have hQC (r : ℝ) (w : Ω) : d.progressiveRealExtension hT.le U r w*
      d.progressiveRealExtension hT.le P r w*θ r w = g r w*q r w := by
    simp only [g,q,P,progressiveRealExtension]
    ring
  exact ⟨K,hKm,hKM,hKI,by simpa only [hQS] using hKQ,by simpa only [hQC] using hJK⟩

end LSV.OriginalLSVCoefficientValues
