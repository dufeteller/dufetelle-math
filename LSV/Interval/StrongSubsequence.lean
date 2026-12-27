/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SliceConvergence

/-!
# Reduction of strong compactness to a spatial error estimate

Time compactness has already been obtained by the corrected moment
equations. At every fixed spatial scale the same subsequence converges
in L¹. Completeness is used on the physical cylinder, not on the
larger space on which we smooth.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

private theorem density_distance {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : Integrable f m) (hg : Integrable g m) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ z, |f z - g z| ∂m := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with x hx hx'
  simp only [Real.dist_eq,hx,hx']

variable {d : Model} {P : Potential d} {D : Directions d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

def SmoothingBound : Prop := ∀ ε > (0:ℝ), ∃ k : ℕ, ∀ n : ℕ,
  (∫ z, |S.smoothed q k n z - d.extended (S.density q n) z| ∂d.ambient) ≤ ε

theorem strong_of_smoothing (B : Bounds P D) (A : Target d)
    (hφ : InteriorTest.Core φ) (hQ : ContinuousOn Q (Icc 0 d.T)) (hμ : d.Lives μ)
    {M : ℝ} (hM : S.Estimates q M) (hb : S.SmoothingBound q) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : Cylinder → ℝ, Integrable p d.cylinder ∧
      Tendsto (fun n => ∫ z, |S.density q (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0) := by
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Icc (S.W n).τ d.T) :
      S.energy n t ≤ M - offset P L := le_sub_iff_add_le.mpr (hM.energy n t ht)
  obtain ⟨σ,hσ,h⟩ := S.law_subsequence q B A he hφ hQ hμ
  let f (n : ℕ) := S.density q (σ n)
  have hi (n : ℕ) : Integrable (f n) d.cylinder := S.integrable_density q _
  let F (n : ℕ) := (hi n).toL1 (f n)
  have hc : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := hb (ε/4) (by positivity)
    obtain ⟨g,hg,hg'⟩ := S.smoothed_limit q hσ h k
    let G := hg.toL1 g
    let a (n : ℕ) := (d.extended_integrable (hi n)).toL1 (d.extended (f n))
    have hed (n m : ℕ) : dist (F n) (F m) = dist (a n) (a m) := by
      unfold F a
      rw [density_distance,density_distance,d.extended_distance]
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hg'.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
    have hh (n : ℕ) (hn : N ≤ n) : dist (a n) G < ε/2 := by
      have hj : Integrable (S.smoothed q k (σ n)) d.ambient :=
        spatialMollification_integrable d.clock k _ (d.extended_measurable (S.measurable q _))
          (d.extended_integrable (hi n))
      apply lt_of_le_of_lt (dist_triangle _ (hj.toL1 _) _)
      rw [dist_comm (a n)]
      unfold a G
      rw [density_distance,density_distance]
      exact (add_lt_add_of_le_of_lt (hk (σ n)) (hN n hn)).trans_eq (by ring)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [hed]
    exact (dist_triangle_right _ _ G).trans_lt ((add_lt_add (hh m hm) (hh n hn)).trans_eq
      (by ring))
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨σ,hσ,p,L1.integrable_coeFn p,?_⟩
  have hd : Tendsto (fun n => dist (F n) p) atTop (𝓝 0) := by
    simpa only [dist_self] using hp.dist (tendsto_const_nhds (x := p))
  apply hd.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [(hi n).coeFn_toL1] with z hz
  exact (Real.dist_eq _ _).trans (congrArg (fun r : ℝ => |r-p z|) hz)

end Approximation
end
end LSV.Interval
