/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.KernelGap

/-!
# Joint narrow and strong compactness for the CIR calibration scheme
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

private theorem density_distance {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : Integrable f m) (hg : Integrable g m) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ z, |f z - g z| ∂m := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with x hx hx'
  simp only [Real.dist_eq,hx,hx']


theorem strong_of_narrow {σ : ℕ → ℕ} {u : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (h : ∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (u t))) :
    ∃ p : Cylinder → ℝ, Integrable p (D.model P).cylinder ∧
      Tendsto (fun n => ∫ z, |F.density (σ n) z - p z| ∂(D.model P).cylinder) atTop (𝓝 0) := by
  have hb := F.smoothing_bound
  let f (n : ℕ) := F.density (σ n)
  have hi (n : ℕ) : Integrable (f n) (D.model P).cylinder := F.integrable_density _
  let U (n : ℕ) := (hi n).toL1 (f n)
  have hc : CauchySeq U := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := hb (ε/4) (by positivity)
    obtain ⟨g,hg,hg'⟩ := F.smoothed_limit h k
    let G := hg.toL1 g
    let a (n : ℕ) := ((D.model P).extended_integrable (hi n)).toL1 ((D.model P).extended (f n))
    have hed (n m : ℕ) : dist (U n) (U m) = dist (a n) (a m) := by
      unfold U a
      rw [density_distance,density_distance,(D.model P).extended_distance]
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hg'.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
    have hh (n : ℕ) (hn : N ≤ n) : dist (a n) G < ε/2 := by
      have hj : Integrable (F.smoothed k (σ n)) (D.model P).ambient :=
        spatialMollification_integrable (D.model P).clock k _ ((D.model P).extended_measurable (F.measurable _))
          ((D.model P).extended_integrable (hi n))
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


theorem compactness (hφ : V5.Tests.Core φ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)) (p : Cylinder → ℝ),
      ContinuousOn ν (Icc 0 D.T) ∧ ν 0 = μ ∧ (∀ t, ∀ᵐ z ∂(ν t : Measure (ℝ × ℝ)), 0 ≤ z.2) ∧
      (∀ t ∈ Icc 0 D.T, (ν t).map Prod.fst = F.Z.Q t) ∧
      (∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t))) ∧
      Integrable p (D.model P).cylinder ∧
      Tendsto (fun n => ∫ z, |F.density (σ n) z - p z| ∂(D.model P).cylinder) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,ν,hc,h₀,hl,hQ,h⟩ := F.narrow_limit hφ
  obtain ⟨p,hi,hp⟩ := F.strong_of_narrow h
  exact ⟨σ,hσ,ν,p,hc,h₀,hl,hQ,h,hi,hp⟩

end Sequence

end
end LSV.Calibration.CIR
