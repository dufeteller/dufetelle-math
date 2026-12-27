/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.RootScores

/-!
# Eventual integration by parts on every positive time slab

The window has begun by the left endpoint for every sufficiently
large index. Only the time of this inclusion depends on the slab.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

namespace Approximation
variable (Z : ScalarRealization H μ) (S : Approximation P μ Z.Q φ L)

theorem direction_slice (hu : S.Direction Z.density v u) (hr : 1 < r)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hs : Integrable (Model.slice (S.scoreDensity Z.density r n) t) d.plane) :
    Integrable (fun z => S.rawField Z.density u n (t,z)) volume ∧
    HasWeakDirectionalDerivative (fun z => d.extended (S.density Z.density n) (t,z))
      (fun z => S.rawField Z.density u n (t,z)) v := by
  let q := Z.density
  let p := S.density q n
  obtain ⟨hi,hm,_⟩ := (S.W n).joint_slice q (S.θ n) (S.continuous n) ht
  obtain ⟨hx,hy,_⟩ := score_variation ((S.W n).live ht).1 hr
    (p := Model.slice p t) (fun _ => S.nonnegative q _ _) hi hm
    (Model.slice_measurable (S.measurable_X q n) t)
    (Model.slice_measurable (S.measurable_Y n) t) hs
  have hb : Integrable (Model.slice (fun z => p z * u n z) t) d.plane := by
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hx
    · exact hy
  have hh := (Model.extended_slice hb).1
  refine ⟨hh,(Model.extended_slice hi).1.locallyIntegrable,hh.locallyIntegrable,?_⟩
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact S.weak_price Z n ht hx
  · exact S.weak_factor Z n ht hy

theorem direction_budget (hu : S.Direction Z.density v u) (hr : 1 < r)
    (hδ : 0 < δ) (hb : S.ScoreBudget Z.density r) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ n, MemLp (S.rootField Z.density u r n) (ENNReal.ofReal r) (d.slab δ)) ∧
      (∀ n, (∫ w, |S.rootField Z.density u r n w|^r ∂d.slab δ) ≤ E) ∧
      ∀ ψ : smoothCompactSpaceTimeTests, ∀ᶠ n in atTop,
        (∫ w, S.rootField Z.density u r n w * ψ w ∂d.slab δ) =
          -(∫ w, (d.extended (S.density Z.density n) w)^(1/r) *
            spaceTimeTestSpatialDerivative v ψ w ∂d.slab δ) := by
  obtain ⟨E,hE,hg⟩ := S.rootField_budget Z.density hu hr hδ hb
  refine ⟨E,hE,fun n => (hg n).1,fun n => (hg n).2.2,fun ψ => ?_⟩
  obtain ⟨C,hC⟩ := hb
  filter_upwards [S.starts.eventually (gt_mem_nhds hδ)] with n hn
  have hp := d.extended_integrable (S.integrable_density Z.density n)
  refine root_testing (D := S.rawField Z.density u n) hr
    (hp.mono_measure (d.slab_le hδ.le)) (d.extended_nonnegative (S.nonnegative Z.density n))
    ?_ (hg n).1 (hg n).2.1 ψ
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := δ) (b := d.T)),
    ae_mono (d.late_le hδ.le) (d.slice_integrable (hC n).1)] with t ht hs
  exact S.direction_slice Z hu hr n ⟨le_trans (le_of_lt hn) ht.1,ht.2⟩ hs

end Approximation
end
end LSV.Interval
