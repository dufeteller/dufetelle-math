/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeGraphDenseTests
import Foundations.Analysis.ZeroTraceEvolutionOperator

/-! Transferring a zero-trace evolution through compatible weak tests. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.Analysis

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The bounded restriction of a solved evolution is the solution of the
restricted equation when the mass, form and source agree on lifts of a
dense family of tests. The new derivative is reconstructed from the
restricted equation in its own dual space. -/
theorem exists_zeroTraceEvolutionOperator_of_transferred_tests {T : ℝ}
    (Q : U →L[ℝ] V) (J : V →L[ℝ] V →L[ℝ] ℝ) (K : U →L[ℝ] U →L[ℝ] ℝ)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (B : ℝ → U →L[ℝ] U →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (hB : AEStronglyMeasurable B (volume.restrict (Ioc 0 T)))
    (C₀ C₁ : ℝ≥0)
    (hC₀ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C₀)
    (hC₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖B t‖ ≤ C₁)
    (G₁ : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) K 0)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (F₁ : Lp (U →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (hG₁ : zeroTraceEvolutionOperator K B hB C₁ hC₁ G₁ = F₁)
    (v : ℕ → V) (z : ℕ → U) (hv : DenseRange v)
    (hMass : ∀ n x, J (Q x) (v n) = K x (z n))
    (hForm : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x, A t (Q x) (v n) = B t x (z n))
    (hSrc : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), F₀ t (v n) = F₁ t (z n)) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ G₀ : zeroTraceTimeGraph (μ := μ) J 0,
      zeroTraceEvolutionOperator J A hA C₀ hC₀ G₀ = F₀ ∧
      G₀.val.1 = (Q.compLpL 2 μ) G₁.val.1 := by
  intro μ
  let u := Q.compLpL 2 μ G₁.val.1
  let A₀ := lpOperatorFamily (p := 2) A hA C₀ hC₀
  let w := F₀-A₀ u
  have hU : u =ᵐ[μ] fun t => Q (G₁.val.1 t) := Q.coeFn_compLpL G₁.val.1
  have h₁ := zeroTraceEvolutionOperator_ae K B hB C₁ hC₁ G₁
  rw [hG₁] at h₁
  have hM (n : ℕ) : ∀ᵐ t ∂μ, J (u t) (v n) = K (G₁.val.1 t) (z n) := by
    filter_upwards [hU] with t ht
    rw [ht]
    exact hMass n _
  have hW (n : ℕ) : ∀ᵐ t ∂μ, w t (v n) = G₁.val.2 t (z n) := by
    filter_upwards [hU, h₁, Lp.coeFn_sub F₀ (A₀ u), lpOperatorFamily_coe A hA C₀ hC₀ u,
      hForm n, hSrc n] with t hu hF hw ha hForm' hSrc'
    change w t = _ at hw
    change A₀ u t = _ at ha
    rw [hw, Pi.sub_apply, sub_apply, hSrc', ha, hu, hForm', hF,
      add_apply, add_sub_cancel_right]
  have hG₀ : (u,w) ∈ zeroTraceTimeGraph (μ := μ) J 0 :=
    mem_zeroTraceTimeGraph_of_transferred_tests J K 0 u w G₁ v z hv hM hW
  refine ⟨⟨(u,w), hG₀⟩, ?_, rfl⟩
  change w+A₀ u = F₀
  exact sub_add_cancel _ _

end DufetelleMath.Analysis
