import Foundations.Analysis.EvolutionGraphCommutator

/-! Spatial difference bounds in the Bochner value coordinate. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A linear bound on the spatial commutator and on the transposed source
difference gives the same first-order bound in the entire zero-trace evolution graph. -/
theorem norm_zeroTraceEvolution_graph_difference_le {T : ℝ}
    (J : V →L[ℝ] V →L[ℝ] ℝ)
    (P : V →L[ℝ] V) (Q : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ)) (hJ : J.comp P = Q.comp J)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0)
    {M K F d : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hE : ∀ u, ‖u‖ ≤ M*‖zeroTraceEvolutionOperator J A hA C hC u‖)
    (hR : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖(A t).comp P-Q.comp (A t)‖ ≤ K*d)
    (hF : let μ := volume.restrict (Ioc 0 T)
      let f := zeroTraceEvolutionOperator J A hA C hC g
      ‖Q.compLpL 2 μ f-f‖ ≤ F*d) :
    let μ := volume.restrict (Ioc 0 T)
    ‖zeroTraceTimeGraphMap (μ := μ) J J 0 P Q hJ g-g‖ ≤ (M*(F+K*‖g.val.1‖))*d := by
  intro μ
  let E := V →L[ℝ] ℝ
  let P₀ := (ContinuousLinearMap.compL ℝ V V E).flip P
  let Q₀ := ContinuousLinearMap.compL ℝ V E E Q
  let R (t : ℝ) := (A t).comp P-Q.comp (A t)
  have hRm : AEStronglyMeasurable R μ :=
    (P₀.continuous.comp_aestronglyMeasurable hA).sub (Q₀.continuous.comp_aestronglyMeasurable hA)
  let Kd : ℝ≥0 := ⟨K*d,mul_nonneg hK hd⟩
  refine (norm_zeroTraceTimeGraphMap_sub_le_of_commutator J P Q hJ A hA C hC R hRm Kd
    hR (ae_of_all _ fun _ => rfl) g hM hE).trans ?_
  let f := zeroTraceEvolutionOperator J A hA C hC g
  change M*(‖Q.compLpL 2 μ f-f‖+(K*d)*‖g.val.1‖) ≤ _
  calc
    _ ≤ M*(F*d+(K*d)*‖g.val.1‖) := mul_le_mul_of_nonneg_left (add_le_add hF le_rfl) hM
    _ = _ := by ring

/-- A linear bound on the spatial commutator and on the transposed source
difference gives the same first-order bound on the Bochner state difference. -/
theorem norm_zeroTraceEvolution_value_difference_le {T : ℝ}
    (J : V →L[ℝ] V →L[ℝ] ℝ)
    (P : V →L[ℝ] V) (Q : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ)) (hJ : J.comp P = Q.comp J)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0)
    {M K F d : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hE : ∀ u, ‖u‖ ≤ M*‖zeroTraceEvolutionOperator J A hA C hC u‖)
    (hR : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖(A t).comp P-Q.comp (A t)‖ ≤ K*d)
    (hF : let μ := volume.restrict (Ioc 0 T)
      let f := zeroTraceEvolutionOperator J A hA C hC g
      ‖Q.compLpL 2 μ f-f‖ ≤ F*d) :
    let μ := volume.restrict (Ioc 0 T)
    ‖P.compLpL 2 μ g.val.1-g.val.1‖ ≤ (M*(F+K*‖g.val.1‖))*d := by
  intro μ
  let G := zeroTraceTimeGraphMap (μ := μ) J J 0 P Q hJ g
  have hG : G.val = (P.compLpL 2 μ g.val.1,Q.compLpL 2 μ g.val.2) :=
    zeroTraceTimeGraphMap_coe J J 0 P Q hJ g
  have hU : ‖P.compLpL 2 μ g.val.1-g.val.1‖ ≤ ‖G-g‖ := by
    change ‖P.compLpL 2 μ g.val.1-g.val.1‖ ≤ max ‖G.val.1-g.val.1‖ ‖G.val.2-g.val.2‖
    rw [hG]
    exact le_max_left _ _
  exact hU.trans (norm_zeroTraceEvolution_graph_difference_le J P Q hJ A hA C hC g hM hK hd hE hR hF)

end DufetelleMath.Analysis
