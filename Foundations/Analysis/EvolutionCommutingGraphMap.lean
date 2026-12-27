/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionOperator

/-! Commuting embeddings of zero-trace evolutions. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.Analysis

/-- A graph map with commuting mass and form identities transports the
physical evolution operator and its source. -/
theorem zeroTraceEvolutionOperator_comp_graphMap {V U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {T : ℝ} (P : U →L[ℝ] V) (Q : (U →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ))
    (J : V →L[ℝ] V →L[ℝ] ℝ) (K : U →L[ℝ] U →L[ℝ] ℝ) (hJ : J.comp P = Q.comp K)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (B : ℝ → U →L[ℝ] U →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (hB : AEStronglyMeasurable B (volume.restrict (Ioc 0 T)))
    (C₀ C₁ : ℝ≥0) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C₀)
    (hC₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖B t‖ ≤ C₁)
    (hAB : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (A t).comp P = Q.comp (B t))
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) K 0) :
    let μ := volume.restrict (Ioc 0 T)
    zeroTraceEvolutionOperator J A hA C₀ hC₀ (zeroTraceTimeGraphMap (μ := μ) K J 0 P Q hJ g) =
      Q.compLpL 2 μ (zeroTraceEvolutionOperator K B hB C₁ hC₁ g) := by
  intro μ
  let G := zeroTraceTimeGraphMap (μ := μ) K J 0 P Q hJ g
  have hg : G.val = (P.compLpL 2 μ g.val.1,Q.compLpL 2 μ g.val.2) :=
    zeroTraceTimeGraphMap_coe K J 0 P Q hJ g
  let f := zeroTraceEvolutionOperator K B hB C₁ hC₁ g
  apply Lp.ext
  filter_upwards [zeroTraceEvolutionOperator_ae J A hA C₀ hC₀ G,
    zeroTraceEvolutionOperator_ae K B hB C₁ hC₁ g,
    P.coeFn_compLpL g.val.1, Q.coeFn_compLpL g.val.2, Q.coeFn_compLpL f, hAB]
    with t h₀ h₁ hp hq hf ht
  change zeroTraceEvolutionOperator J A hA C₀ hC₀ G t = _ at h₀
  change f t = _ at h₁
  rw [h₀,hg,hp,hq,hf,h₁,map_add]
  congr 1
  exact DFunLike.congr_fun ht _

end DufetelleMath.Analysis
