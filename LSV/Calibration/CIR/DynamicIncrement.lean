/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicAction

/-!
# The signed distributional identity for adjacent scales and its global integrability
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}


theorem adjacent_balance (H : Interior D c d) (hw : Integrable U.burden U.law)
    (T : Pulse c d K L ψ η χ) :
    let a := fun z => U.F.q.q z*tested ψ η χ (U.jump n i) (U.flowDelta n i) (U.sourceDelta n i) z
    Integrable a (area c d) ∧ (∫ z, a z ∂area c d) = 0 := by
  obtain ⟨hl,he⟩ := U.localized_action n i H hw T
  obtain ⟨hl',he'⟩ := U.localized_action (n+1) i H hw T
  have hh : (fun z => U.F.q.q z*tested ψ η χ (U.jump n i) (U.flowDelta n i)
      (U.sourceDelta n i) z) = fun z => U.localized (n+1) i ψ η χ z - U.localized n i ψ η χ z := by
    funext z
    unfold localized tested jump flowDelta sourceDelta
    ring
  dsimp only
  rw [hh]
  exact ⟨hl'.sub hl,by rw [integral_sub hl' hl,he,he',sub_zero]⟩

theorem jump_integrable : Integrable (U.jump n i) U.law := by
  refine (U.one_budget.integrable.const_mul (2*(C P.ν*(3*Bin.K*width P n)))).mono'
    (U.jump_meas n i).aestronglyMeasurable ?_
  filter_upwards [U.paid_values] with z hz
  simpa only [Real.norm_eq_abs,mul_one] using U.jump_bound n i hz

theorem flowDelta_integrable (hw : Integrable U.burden U.law) :
    Integrable (U.flowDelta n i) U.law := by
  have hi (j : ℕ) : Integrable (U.localizedFlow j i) U.law :=
    (U.coefficient_integrable j i (U.flow_int j hw)).1.add
      (U.coefficient_integrable j i (U.flow_int 0 hw)).2.1
  exact (hi (n+1)).sub (hi n)

theorem sourceDelta_integrable (hw : Integrable U.burden U.law) :
    Integrable (U.sourceDelta n i) U.law := by
  have hi (j : ℕ) : Integrable (U.localizedSource j i) U.law := by
    refine ((U.total_int hw).const_mul
      (rateCost P D.H.hi*Λ j*(2*√((radius i)⁻¹/radius j)))).mono'
      (U.localizedSource_meas j i).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using U.localizedSource_scale j i (.inl rfl)
  exact (hi (n+1)).sub (hi n)

end Quadratic.Construction
end
end LSV.Calibration.CIR
