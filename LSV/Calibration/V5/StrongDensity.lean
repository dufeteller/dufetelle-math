/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Smoothing

/-!
# A single subsequence with narrow convergence at every date and strong L¹ convergence
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)

private theorem density_distance {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : Integrable f m) (hg : Integrable g m) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ z, |f z - g z| ∂m := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with x hx hx'
  simp only [Real.dist_eq,hx,hx']


theorem strong_of_narrow {σ : ℕ → ℕ} {u : ℝ → ProbabilityMeasure (ℝ × ℝ)}
    (h : ∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (u t))) :
    ∃ p : Cylinder → ℝ, Integrable p d.scalarModel.cylinder ∧
      Tendsto (fun n => ∫ z, |F.density (σ n) z - p z| ∂d.scalarModel.cylinder) atTop (𝓝 0) := by
  have hr : B.Allows (2*B.h/(1+B.h)) := by
    have hh := B.one_lt
    have he : 0 < 1+B.h := by linarith
    have hb : 2*B.h/(1+B.h) < 2 := (div_lt_iff₀ he).mpr (by linarith)
    refine ⟨(lt_div_iff₀ he).mpr (by linarith),hb,?_⟩
    rw [show 2*B.h/(1+B.h)/(2-2*B.h/(1+B.h)) = B.h from
      (div_eq_iff (sub_pos.mpr hb).ne').mpr (by field_simp; ring)]
    exact B.lt_max
  have hb := F.smoothing_of_variation (F.variation_of_scores hr)
  let f (n : ℕ) := F.density (σ n)
  have hi (n : ℕ) : Integrable (f n) d.scalarModel.cylinder := F.integrable_density _
  let U (n : ℕ) := (hi n).toL1 (f n)
  have hc : CauchySeq U := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := hb (ε/4) (by positivity)
    obtain ⟨g,hg,hg'⟩ := F.smoothed_limit h k
    let G := hg.toL1 g
    let a (n : ℕ) := (d.scalarModel.extended_integrable (hi n)).toL1 (d.scalarModel.extended (f n))
    have hed (n m : ℕ) : dist (U n) (U m) = dist (a n) (a m) := by
      unfold U a
      rw [density_distance,density_distance,d.scalarModel.extended_distance]
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hg'.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
    have hh (n : ℕ) (hn : N ≤ n) : dist (a n) G < ε/2 := by
      have hj : Integrable (F.smoothed k (σ n)) d.scalarModel.ambient :=
        spatialMollification_integrable d.scalarModel.clock k _ (d.scalarModel.extended_measurable (F.measurable _))
          (d.scalarModel.extended_integrable (hi n))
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


theorem compactness (hφ : Tests.Core φ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)) (p : Cylinder → ℝ),
      ContinuousOn ν (Icc 0 d.T) ∧ ν 0 = μ ∧ (∀ t, d.Lives (ν t)) ∧
      (∀ t ∈ Icc 0 d.T, (ν t).map Prod.fst = Z.Q t) ∧
      (∀ t, Tendsto (fun n => F.law (σ n) t) atTop (𝓝 (ν t))) ∧
      Integrable p d.scalarModel.cylinder ∧
      Tendsto (fun n => ∫ z, |F.density (σ n) z - p z| ∂d.scalarModel.cylinder) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,ν,hc,h₀,hl,hQ,h⟩ := F.narrow_limit hφ
  obtain ⟨p,hi,hp⟩ := F.strong_of_narrow h
  exact ⟨σ,hσ,ν,p,hc,h₀,hl,hQ,h,hi,hp⟩

end Sequence
end
end LSV.Calibration.V5
