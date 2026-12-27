/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.StrongSolution
import LSV.Calibration.V5.ScalarProposition

/-!
# Theorem 1 and Corollary 1 with the scalar hypothesis (H) of V5
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


variable {μ : ProbabilityMeasure (ℝ × ℝ)}

/-- Selection precedes the integrability check on the physical scale.
The scalar marginal is the unique marginal supplied by (H). -/
theorem select (H : Target d) (B : Bounds P D) (hμ : P.Initial μ) :
    ∃ S : Solution H B μ (H.prices μ), Selected S := by
  let Z := Classical.choose (H.coupling μ)
  have he : PriceEquation d.a d.T Z.Q := Classical.choose_spec (H.coupling μ)
  obtain ⟨q,_⟩ := (H.scalar_proposition μ).2
  obtain ⟨Y⟩ := H.score_data B he q
  obtain ⟨W,hw,_,_,_,price⟩ := H.scalar_law hμ
  apply selected_of_score (Z := Z) H Y hμ he
  intro t ht
  change Integrable Real.exp (H.prices μ t : Measure ℝ) ∧
    (∫ x, Real.exp x ∂(H.prices μ t : Measure ℝ)) = ∫ x, Real.exp x ∂(H.prices μ 0 : Measure ℝ)
  rw [H.prices_eq W hw ht,H.prices_eq W hw (left_mem_Icc.mpr d.T_pos.le)]
  exact price _ ht

/-- Theorem 1, including (13), both conclusions of (14), and calibration
of the original variance. The last premise is exactly (9). -/
theorem weak_existence (H : Target d) (B : Bounds P D) (hμ : P.Initial μ)
    (hc : B.ScaleIntegrable (H.prices μ)) :
    ∃ S : Solution H B μ (H.prices μ), Selected S ∧ S.Calibrated := by
  obtain ⟨S,hS⟩ := select H B hμ
  exact ⟨S,hS,S.calibrated hc⟩

/-- Corollary 1 for the very same selected law. Factor uniqueness is
needed only at the given initial marginal. -/
theorem strong_existence.{u} (H : Target d) (B : Bounds P D) (hμ : P.Initial μ)
    (hc : B.ScaleIntegrable (H.prices μ)) (ha : Autonomous d) (hu : FactorUnique d μ) :
    ∃ S : Solution H B μ (H.prices μ), Selected S ∧ S.Calibrated ∧ StronglyRealizable.{u} S := by
  obtain ⟨S,hS,hc'⟩ := weak_existence H B hμ hc
  exact ⟨S,hS,hc',hS.strongly_realizable ha hu hc⟩

end
end LSV.Calibration.V5
