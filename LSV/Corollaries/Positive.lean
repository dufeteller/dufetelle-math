/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.PositiveCosts
import LSV.Corollaries.Real

/-!
# Corollary 2 · positive factors with a local Feller bound
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

variable {d : Model} {s : Point → ℝ} {ν γ ω : ℝ}

/-- The endpoint is not required in the initial moments or in the
Sobolev range. The construction of the potential uses the initial law
but is independent of the requested regularity exponent. -/
theorem positive_factor_calibrated_weak_existence (A : Target d)
    {J : Sections d s} (H : PositiveProfile J ν γ ω)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : PositiveInitial μ ν) :
    Nonempty (Solution A μ (2*ν/(ν+gStar γ ω))) := by
  let S := Powers.build H hμ
  obtain ⟨B,hB⟩ := H.bounds S
  obtain ⟨Z⟩ := LSV.Interval.calibrated_weak_existence A B μ S.admissible
  refine ⟨⟨_,_,B,Z,fun r => ?_⟩⟩
  have hg : 0 < gStar γ ω := zero_lt_one.trans_le (le_max_left _ _)
  have hn := hg.trans H.strict
  have h : 2*(ν/gStar γ ω)/(1+ν/gStar γ ω) = 2*ν/(ν+gStar γ ω) := by
    field_simp
    ring
  rw [Bounds.allows_finite hB,h]

end
end LSV.Interval.Corollaries
