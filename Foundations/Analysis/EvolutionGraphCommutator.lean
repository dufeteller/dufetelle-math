import Foundations.Analysis.EvolutionCommutingGraphMap

/-! Localized difference estimates from the weak evolution and a form commutator. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A spatial map that transposes the mass through the dual map (Q)
changes the weak operator by exactly the spatial form commutator. -/
theorem zeroTraceEvolutionOperator_graphMap_commutator {T : ℝ}
    (J : V →L[ℝ] V →L[ℝ] ℝ)
    (P : V →L[ℝ] V) (Q : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ)) (hJ : J.comp P = Q.comp J)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    (R : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hR : AEStronglyMeasurable R (volume.restrict (Ioc 0 T)))
    (D : ℝ≥0) (hD : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖R t‖ ≤ D)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (A t).comp P-Q.comp (A t) = R t)
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :
    let μ := volume.restrict (Ioc 0 T)
    let E := zeroTraceEvolutionOperator J A hA C hC
    E (zeroTraceTimeGraphMap (μ := μ) J J 0 P Q hJ g) =
      Q.compLpL 2 μ (E g)+lpOperatorFamily (p := 2) R hR D hD g.val.1 := by
  intro μ E
  let G := zeroTraceTimeGraphMap (μ := μ) J J 0 P Q hJ g
  let F := E g
  let H := lpOperatorFamily (p := 2) R hR D hD g.val.1
  have hG : G.val = (P.compLpL 2 μ g.val.1,Q.compLpL 2 μ g.val.2) :=
    zeroTraceTimeGraphMap_coe J J 0 P Q hJ g
  change E G = Q.compLpL 2 μ F+H
  apply Lp.ext
  filter_upwards [zeroTraceEvolutionOperator_ae J A hA C hC G,
    zeroTraceEvolutionOperator_ae J A hA C hC g,
    P.coeFn_compLpL g.val.1,Q.coeFn_compLpL g.val.2,Q.coeFn_compLpL F,he,
    lpOperatorFamily_coe R hR D hD g.val.1,Lp.coeFn_add (Q.compLpL 2 μ F) H]
    with t h₀ h₁ hp hq hf ht hh ha
  change E G t = _ at h₀
  change F t = _ at h₁
  change H t = _ at hh
  rw [h₀,hG,hp,hq,ha,Pi.add_apply,hf,h₁,hh,map_add,← ht]
  change _ = Q (g.val.2 t)+Q (A t (g.val.1 t))+(A t (P (g.val.1 t))-Q (A t (g.val.1 t)))
  abel

/-- A bounded inverse controls the graph difference by the transposed
source difference and the essential operator norm of the form commutator. -/
theorem norm_zeroTraceTimeGraphMap_sub_le_of_commutator {T : ℝ}
    (J : V →L[ℝ] V →L[ℝ] ℝ)
    (P : V →L[ℝ] V) (Q : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ)) (hJ : J.comp P = Q.comp J)
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    (R : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hR : AEStronglyMeasurable R (volume.restrict (Ioc 0 T)))
    (D : ℝ≥0) (hD : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖R t‖ ≤ D)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (A t).comp P-Q.comp (A t) = R t)
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ u, ‖u‖ ≤ M*‖zeroTraceEvolutionOperator J A hA C hC u‖) :
    let μ := volume.restrict (Ioc 0 T)
    let F := zeroTraceEvolutionOperator J A hA C hC g
    ‖zeroTraceTimeGraphMap (μ := μ) J J 0 P Q hJ g-g‖ ≤
      M*(‖Q.compLpL 2 μ F-F‖+(D : ℝ)*‖g.val.1‖) := by
  intro μ F
  let E := zeroTraceEvolutionOperator J A hA C hC
  let G := zeroTraceTimeGraphMap (μ := μ) J J 0 P Q hJ g
  let H := lpOperatorFamily (p := 2) R hR D hD g.val.1
  have hH : ‖H‖ ≤ D*‖g.val.1‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [lpOperatorFamily_coe R hR D hD g.val.1,hD] with t ht hb
    change H t = _ at ht
    rw [ht]
    exact ((R t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hEq : E G = Q.compLpL 2 μ F+H :=
    zeroTraceEvolutionOperator_graphMap_commutator J P Q hJ A hA C hC R hR D hD he g
  refine (hE (G-g)).trans (mul_le_mul_of_nonneg_left ?_ hM)
  change ‖E (G-g)‖ ≤ _
  rw [map_sub,hEq,show E g = F from rfl,add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hH)

end DufetelleMath.Analysis
