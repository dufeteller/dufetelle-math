/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.VariableBrownian
import LSV.PositiveFactor.Scaffold.GeneralPhysicalField
import LSV.PositiveFactor.Scaffold.PhysicalCommonLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- Transfer the four strong limiting products to integrable physical
coefficients on the SAME physical occupation. -/
theorem positive_physical_coefficient_budgets {T : ℝ} {hT : 0 < T}
    {Qn : ℕ → ProbabilityMeasure (PositivePath T)} {pn : ℕ → PositiveSpaceTime → ℝ}
    {μlog : ProbabilityMeasure (ℝ × ℝ)} {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}
    (C : PositiveCommonLimit T hT Qn pn μlog q)
    (A B b ρ : PositiveSpaceTime → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hb : Measurable b) (hρ : Measurable ρ)
    (hAi : Integrable (fun w => A (spaceTimeExp w)*C.density w) (positiveCylinder T))
    (hBi : Integrable (fun w => B (spaceTimeExp w)*C.density w) (positiveCylinder T))
    (hbi : Integrable (fun w => b (spaceTimeExp w)*C.density w) (positiveCylinder T))
    (hCi : Integrable (fun w => ρ (spaceTimeExp w)*Real.sqrt (A (spaceTimeExp w))*
      Real.sqrt (B (spaceTimeExp w))*C.density w) (positiveCylinder T)) :
    let c := positivePhysicalField A B b ρ hA hB hb hρ
    (∀ i, Integrable (c.drift i) (occupation T hT.le C.physicalLaw)) ∧
      (∀ i, Integrable (c.covariance i) (occupation T hT.le C.physicalLaw)) := by
  intro c
  have ha := C.physical_integrable_of_log_weighted A hA hAi
  have hB' := C.physical_integrable_of_log_weighted B hB hBi
  have hb' := C.physical_integrable_of_log_weighted b hb hbi
  have hC' := C.physical_integrable_of_log_weighted _ ((hρ.mul hA.sqrt).mul hB.sqrt) hCi
  constructor
  · intro i
    fin_cases i
    · exact ha.neg.div_const 2
    · exact hb'
  · intro i
    fin_cases i
    · exact ha
    · exact hC'
    · exact hB'

/-- Fixed physical law: reconstruct correlated Brownian motions and both
original-coordinate integral equations on one event for all times. -/
theorem positive_sde_from_compact_problem
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact ((0 : ℝ) ≤ d.T)]
    (A B b ρ : PositiveSpaceTime → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hb : Measurable b) (hρ : Measurable ρ) (hAp : ∀ w, 0 < A w) (hBp : ∀ w, 0 < B w)
    (hρb : ∀ w, |ρ w| ≤ 1) (P : ProbabilityMeasure (Path d.T))
    (hD : ∀ i, Integrable ((positivePhysicalField A B b ρ hA hB hb hρ).drift i) (occupation d.T hT.le P))
    (hC : ∀ i, Integrable ((positivePhysicalField A B b ρ hA hB hb hρ).covariance i) (occupation d.T hT.le P))
    (hcompact : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Martingale ((positivePhysicalField A B b ρ hA hB hb hρ).pathGeneratorCompensated φ d.T hT.le)
        (planarNaturalPathFiltration d.T) (P : Measure (Path d.T)))
    (hY : ∀ᵐ u ∂(P : Measure (Path d.T)), ∀ t : Icc (0 : ℝ) d.T, 0 < (u t).2) :
    let μ := (P : Measure (Path d.T))
    let ℱ := completedNatural d.T P
    ∃ W R I J : Path d.T → C(Icc (0 : ℝ) d.T, ℝ),
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => W u t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => R u t) ∧
      Martingale (fun t u => W u t*R u t-d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun t u => ρ (t.1,u t))) t u) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => W u t)
        (d.progressiveRealExtension hT.le (fun t u => Real.sqrt (A (t.1,u t)))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => R u t)
        (d.progressiveRealExtension hT.le (fun t u => Real.sqrt (B (t.1,u t)))) J ∧
      (∀ᵐ u ∂μ, ∀ t : Icc (0 : ℝ) d.T, 0 < (u t).2 ∧
        (u t).1 = (u ⟨0,le_rfl,hT.le⟩).1 - planarPathCoefficientIntegral A d.T hT.le t u/2 + I u t ∧
        (u t).2 = (u ⟨0,le_rfl,hT.le⟩).2 + planarPathCoefficientIntegral b d.T hT.le t u + J u t) := by
  let c := positivePhysicalField A B b ρ hA hB hb hρ
  obtain ⟨V⟩ := canonical_covariance_certificate d hT c P hD hC hcompact
  obtain ⟨W,R,I,J,hW,hR,hcorr,hI,hJ,hIJ⟩ := positive_canonical_brownian_reconstruction d hT c P hC
    (positive_field_diag A B b ρ hA hB hb hρ hAp hBp) V ρ hρ hρb (fun _ => rfl)
  refine ⟨W,R,I,J,hW,hR,hcorr,hI,hJ,?_⟩
  filter_upwards [hIJ,hY] with u hu hy
  intro t
  refine ⟨hy t,?_,?_⟩
  · have h := (hu t).1
    have hd : planarPathCoefficientIntegral (c.drift 0) d.T hT.le t u =
        -planarPathCoefficientIntegral A d.T hT.le t u/2 := by
      unfold planarPathCoefficientIntegral
      change (∫ s in Ioc 0 t.1, -A (s,u (scalarTimeClamp d.T hT.le s))/2) = _
      rw [integral_div,integral_neg]
    change I u t = (u t).1-(u ⟨0,le_rfl,hT.le⟩).1-
      planarPathCoefficientIntegral (c.drift 0) d.T hT.le t u at h
    rw [hd] at h
    linarith only [h]
  · have h := (hu t).2
    change J u t = (u t).2-(u ⟨0,le_rfl,hT.le⟩).2-
      planarPathCoefficientIntegral b d.T hT.le t u at h
    linarith only [h]

end
end LSV.PositiveFactor.Scaffold
