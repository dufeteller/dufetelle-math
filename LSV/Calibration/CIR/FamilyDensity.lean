/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilySmoothLimit

/-!
# Strong compactness of the regularized joint densities
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))
  (hm : P.ν ≤ m) (hm₁ : 1 ≤ (m:ℝ)) (hN : F.Bounded)

private theorem density_distance {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : Integrable f m) (hg : Integrable g m) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ z, |f z - g z| ∂m := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with x hx hx'
  simp only [Real.dist_eq,hx,hx']



include hi hm hm₁ hN in
theorem density_limit :
    ∃ p : Cylinder → ℝ, Integrable p (D.model P).cylinder ∧
      Tendsto (fun n => ∫ z, |F.density (L.σ n) z - p z| ∂(D.model P).cylinder) atTop (𝓝 0) := by
  have hb := F.smoothing_bound hi hm hm₁ hN
  let f (n : ℕ) := F.density (L.σ n)
  have hi (n : ℕ) : Integrable (f n) (D.model P).cylinder := (F.U (L.σ n)).h.density.1
  let U (n : ℕ) := (hi n).toL1 (f n)
  have hc : CauchySeq U := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := hb (ε/4) (by positivity)
    obtain ⟨g,hg,hg'⟩ := L.smoothed_limit k
    let G := hg.toL1 g
    let a (n : ℕ) := ((D.model P).extended_integrable (hi n)).toL1 ((D.model P).extended (f n))
    have hed (n m : ℕ) : dist (U n) (U m) = dist (a n) (a m) := by
      unfold U a
      rw [density_distance,density_distance,(D.model P).extended_distance]
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hg'.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
    have hh (n : ℕ) (hn : N ≤ n) : dist (a n) G < ε/2 := by
      have hj : Integrable (F.smoothed k (L.σ n)) (D.model P).ambient :=
        F.smoothed_integrable _ _
      apply lt_of_le_of_lt (dist_triangle _ (hj.toL1 _) _)
      rw [dist_comm (a n)]
      unfold a G
      rw [density_distance,density_distance]
      exact (add_lt_add_of_le_of_lt (hk (L.σ n)) (hN n hn)).trans_eq (by ring)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [hed]
    exact (dist_triangle_right _ _ G).trans_lt ((add_lt_add (hh m hm) (hh n hn)).trans_eq
      (by ring))
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p,L1.integrable_coeFn p,?_⟩
  have hd : Tendsto (fun n => dist (U n) p) atTop (𝓝 0) := by
    simpa only [dist_self] using hp.dist (tendsto_const_nhds (x := p))
  apply hd.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [(hi n).coeFn_toL1] with z hz
  exact (Real.dist_eq _ _).trans (congrArg (fun r : ℝ => |r-p z|) hz)



include hi hm hm₁ hN in
theorem borel_limit :
    ∃ g : Cylinder → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧
      Strong (D.model P).cylinder (fun n => F.density (L.σ n)) g := by
  obtain ⟨p,hp,ht⟩ := L.density_limit hi hm hm₁ hN
  have h : Strong (D.model P).cylinder (fun n => F.density (L.σ n)) p :=
    ⟨hp,fun n => (F.U _).h.density.1,ht⟩
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 _ _ h.2.1 h.1 h.2.2
  let g (z) := |h.1.1.mk p z|
  have hg : p =ᵐ[(D.model P).cylinder] g := by
    filter_upwards [h.1.1.ae_eq_mk,hae] with z hz ht
    have hp : 0 ≤ p z := ge_of_tendsto ht (Eventually.of_forall (fun n => (F.U _).h.nonnegative _))
    exact (abs_of_nonneg hp).symm.trans (congrArg abs hz)
  refine ⟨g,h.1.1.stronglyMeasurable_mk.measurable.norm,fun z => abs_nonneg _,
    h.1.congr hg,h.2.1,h.2.2.congr' ?_⟩
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [hg] with z hz
  simp only [hz]


end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
