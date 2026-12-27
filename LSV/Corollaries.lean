/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Heston

/-!
# Three applications of the open-interval theorem and deterministic starts
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

/-!
Use `LSV.Corollaries.Real`, `LSV.Corollaries.Positive` or
`LSV.Corollaries.Heston` for the individual existence proofs. All the
applications below use the joint-law formulations unchanged.
-/

def pointLaw (x y : ℝ) : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac (x,y),inferInstance⟩

theorem point_integrable (x y : ℝ) (f : ℝ × ℝ → ℝ) :
    Integrable f (pointLaw x y : Measure (ℝ × ℝ)) :=
  integrable_dirac (by simp)

theorem PositiveInitial.point (ν x : ℝ) {y : ℝ} (hy : 0 < y) :
    PositiveInitial (pointLaw x y) ν := by
  refine ⟨?_,point_integrable x y _,fun _ _ => point_integrable x y _,
    fun _ _ _ => point_integrable x y _⟩
  exact (ae_dirac_iff (a := (x,y)) (p := fun w => 0 < w.2)
    (measurable_snd measurableSet_Ioi)).mpr hy

/-- This covers constant parameters and also any constant pointwise ratio. -/
theorem HestonData.index_of_constant_ratio (H : HestonData) {ν : ℝ}
    (h : ∀ t ∈ Icc 0 H.T, H.ratio t = ν) : H.index = ν := by
  have he : H.ratio '' Icc 0 H.T = {ν} := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact h t ht
    · rintro (rfl : x = ν)
      exact ⟨0,⟨le_rfl,H.Tpos.le⟩,h _ ⟨le_rfl,H.Tpos.le⟩⟩
  rw [index,he,csInf_singleton]

end
end LSV.Interval.Corollaries
