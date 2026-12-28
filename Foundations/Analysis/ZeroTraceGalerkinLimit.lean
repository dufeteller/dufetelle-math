/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionOperator
import Foundations.Analysis.GalerkinStrongConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Weak limits of Galerkin equations in the Bochner zero-trace graph. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
open TopologicalSpace

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V]

/-- Uniformly bounded Galerkin states whose integrated weak equations hold
on increasing dense spaces yield a preimage of the full evolution
operator. Tests in time are retained before passing to the weak limit. -/
theorem exists_zeroTraceEvolution_preimage_of_galerkin
    (J : V →L[ℝ] V →L[ℝ] ℝ) {T : ℝ}
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (S : ℕ → Submodule ℝ V) (hS : Monotone S) (hDense : Dense (⋃ n, (S n : Set V)))
    (U : ℕ → Lp V 2 (volume.restrict (Ioc 0 T))) {M : ℝ} (hM : ∀ n, ‖U n‖ ≤ M)
    (hEq :
      let μ := volume.restrict (Ioc 0 T)
      let B := lpOperatorFamily (p := 2) A hA C hC
      ∀ n v, v ∈ S n →
        ((ContinuousLinearMap.apply ℝ ℝ v).compLpL 2 μ)
          ((J.compLpL 2 μ) (U n) - timePrimitiveLp 0 (F-B (U n))) = 0) :
    ∃ G : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0,
      zeroTraceEvolutionOperator J A hA C hC G = F := by
  let μ := volume.restrict (Ioc 0 T)
  let X := ↥(Lp V 2 μ)
  let Y := ↥(Lp (V →L[ℝ] ℝ) 2 μ)
  let B := lpOperatorFamily (p := 2) A hA C hC
  let P : Y →L[ℝ] Y := timePrimitiveLp 0
  let K : X →L[ℝ] Y := J.compLpL 2 μ + P.comp B
  let E (v : V) : Y →L[ℝ] Lp ℝ 2 μ := (ContinuousLinearMap.apply ℝ ℝ v).compLpL 2 μ
  let W := ⋃ n, (S n : Set V)
  let I := W × Lp ℝ 2 μ
  let Q (i : I) : Y →L[ℝ] ℝ := (innerSL ℝ i.2).comp (E i.1.val)
  have hEventually (i : I) : ∀ᶠ n in atTop, (Q i).comp K (U n) = Q i (P F) := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp i.1.property
    refine eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
    have h := hEq m i.1.val (hS hm hn)
    change E i.1.val ((J.compLpL 2 μ) (U m) - P (F-B (U m))) = 0 at h
    rw [map_sub, map_sub, map_sub] at h
    have h' : E i.1.val (K (U m)) = E i.1.val (P F) := by
      change E i.1.val ((J.compLpL 2 μ) (U m) + P (B (U m))) = _
      rw [map_add, ← sub_eq_zero]
      convert h using 1
      abel
    exact congrArg (fun y => innerSL ℝ i.2 y) h'
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology X := inferInstance
  let : TopologicalSpace.SeparableSpace X := inferInstance
  obtain ⟨x, -, hx⟩ := exists_weak_solution_of_galerkin_tests U hM
    (fun i : I => (Q i).comp K) (fun i : I => Q i (P F)) hEventually
  let R := K x-P F
  have hProbe (v : W) : E v.val R = 0 := by
    have h := hx (v, E v.val R)
    change ⟪E v.val R, E v.val (K x)⟫_ℝ = ⟪E v.val R, E v.val (P F)⟫_ℝ at h
    have hZ : ⟪E v.val R, E v.val R⟫_ℝ = 0 := by
      calc
        _ = ⟪E v.val R, E v.val (K x) - E v.val (P F)⟫_ℝ :=
          congrArg (fun y => ⟪E v.val R, y⟫_ℝ) (map_sub (E v.val) (K x) (P F))
        _ = 0 := by rw [inner_sub_right, h, sub_self]
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hZ
  let : Nonempty W := hDense.nonempty.to_subtype
  obtain ⟨v, hv⟩ := exists_dense_seq W
  have hV : DenseRange (fun n => (v n : V)) := hDense.denseRange_val.comp hv continuous_subtype_val
  have hAE (n : ℕ) : ∀ᵐ t ∂μ, R t (v n).val = 0 := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (v n).val).coeFn_compLpL (p := 2) (μ := μ) R
    change E (v n).val R =ᵐ[μ] _ at h
    rw [hProbe (v n)] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  have hzero : (R : ℝ → V →L[ℝ] ℝ) =ᵐ[μ] (0 : ℝ → V →L[ℝ] ℝ) := by
    filter_upwards [ae_all_iff.mpr hAE] with t ht
    change R t = 0
    ext v'
    change R t v' = 0
    exact hV.induction_on v' (isClosed_eq (R t).continuous continuous_const) ht
  have hResidual : R = 0 := Lp.ext (hzero.trans (Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ).symm)
  have hK : K x = P F := sub_eq_zero.mp hResidual
  let z := F-B x
  have hz : (x,z) ∈ zeroTraceTimeGraph (μ := μ) J 0 := by
    change (J.compLpL 2 μ) x - P z = 0
    change (J.compLpL 2 μ) x + P (B x) = P F at hK
    change (J.compLpL 2 μ) x-P (F-B x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (eq_sub_of_add_eq hK)
  exact ⟨⟨(x,z),hz⟩, sub_add_cancel _ _⟩

end DufetelleMath.Analysis
