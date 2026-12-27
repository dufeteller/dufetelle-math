/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.RealProfile
import LSV.Interval.GeneralTheorem

/-!
# Corollary 1 · real factors with sub-Gaussian growth
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

/-- All fields of the 2.1.0 solution are retained. The strict range is
written explicitly and the witness precedes both time and exponent. -/
structure Solution (A : Target d) (μ : ProbabilityMeasure (ℝ × ℝ)) (rMax : ℝ) where
  potential : Potential d
  directions : Directions d
  bounds : Bounds potential directions
  selected : CalibratedSolution A bounds μ
  range : ∀ r : ℝ, bounds.Allows r ↔ 1 < r ∧ r < rMax

theorem Solution.regularity {rMax : ℝ} (S : Solution A μ rMax) {δ r : ℝ}
    (hδ : 0 < δ) (hr : 1 < r) (hr' : r < rMax) :
    Sobolev d (d.extended S.selected.p) δ r :=
  S.selected.regularity _ hδ _ ((S.range r).mpr ⟨hr,hr'⟩)

/-- Real-valued factor, arbitrary joint initial law. The Gaussian
moment is required for some positive exponent only. -/
theorem real_calibrated_weak_existence (A : Target d)
    {J : Sections d d.eta} (H : RealProfile J) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hx : Integrable (fun w => Real.exp w.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∃ l : ℝ, 0 < l ∧
      Integrable (fun w => Real.exp (2*l*w.2^2)) (μ : Measure (ℝ × ℝ))) :
    Nonempty (Solution A μ 2) := by
  obtain ⟨l,hl,hy⟩ := hy
  obtain ⟨B,hB⟩ := H.bounds hl
  obtain ⟨S⟩ := LSV.Interval.calibrated_weak_existence A B μ (H.initial hl hx hy)
  exact ⟨⟨_,_,B,S,fun _ => Bounds.allows_infinite hB⟩⟩

end
end LSV.Interval.Corollaries
