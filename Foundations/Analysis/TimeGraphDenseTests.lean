/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimePrimitiveLp

/-! Recovering the zero-trace Bochner graph from countably many spatial tests. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The integrated time graph constraint follows from its scalar
identities on a countable dense family of spatial tests. -/
theorem mem_zeroTraceTimeGraph_of_dense_tests {T : ℝ}
    (J : V →L[ℝ] V →L[ℝ] ℝ) (b : ℝ)
    (u : Lp V 2 (volume.restrict (Ioc 0 T)))
    (w : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (v : ℕ → V) (hv : DenseRange v)
    (h : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      J (u t) (v n) = ∫ s in b..t, w s (v n) ∂volume.restrict (Ioc 0 T)) :
    (u,w) ∈ zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J b := by
  let μ := volume.restrict (Ioc 0 T)
  have iw : Integrable w μ := (Lp.memLp w).integrable (by norm_num)
  refine (mem_zeroTraceTimeGraph J b u w).2 ?_
  filter_upwards [ae_all_iff.mpr h] with t ht
  ext x
  have hCont : IsClosed {x : V | J (u t) x = (∫ s in b..t, w s ∂μ) x} :=
    isClosed_eq (J (u t)).continuous (∫ s in b..t, w s ∂μ).continuous
  refine hv.induction_on x hCont fun n => ?_
  let e : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v n)
  change J (u t) (v n) = e (∫ s in b..t, w s ∂μ)
  rw [← e.intervalIntegral_comp_comm iw.intervalIntegrable]
  exact ht n

/-- An actual weak evolution transfers to another form domain once its
mass and derivative pairings agree on a countable dense set in that
domain. The test lifts themselves need no continuous extension. -/
theorem mem_zeroTraceTimeGraph_of_transferred_tests {T : ℝ}
    (J : V →L[ℝ] V →L[ℝ] ℝ) (K : U →L[ℝ] U →L[ℝ] ℝ) (b : ℝ)
    (u : Lp V 2 (volume.restrict (Ioc 0 T)))
    (w : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)))
    (U₀ : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) K b)
    (v : ℕ → V) (z : ℕ → U) (hv : DenseRange v)
    (hMass : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      J (u t) (v n) = K (U₀.val.1 t) (z n))
    (hDeriv : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), w t (v n) = U₀.val.2 t (z n)) :
    (u,w) ∈ zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J b := by
  let μ := volume.restrict (Ioc 0 T)
  apply mem_zeroTraceTimeGraph_of_dense_tests J b u w v hv
  intro n
  let e : (U →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (z n)
  have iw : Integrable U₀.val.2 μ := (Lp.memLp U₀.val.2).integrable (by norm_num)
  have h := (mem_zeroTraceTimeGraph K b U₀.val.1 U₀.val.2).1 U₀.property
  filter_upwards [h, hMass n] with t ht hMt
  rw [hMt, ht]
  change e (∫ s in b..t, U₀.val.2 s ∂μ) = _
  rw [← e.intervalIntegral_comp_comm iw.intervalIntegrable]
  have hEq : (fun t => w t (v n)) =ᵐ[μ] fun t => e (U₀.val.2 t) := hDeriv n
  exact intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hEq.symm)

end DufetelleMath.Analysis
