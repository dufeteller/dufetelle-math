/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointMass

/-!
# A space-time generator before establishing absolute continuity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))


def action (φ : smoothCompactTests) (w : Cylinder) :=
  Joint.raw D P φ w.1 (L.M hi w.1) w.2

theorem action_meas (φ : smoothCompactTests) : Measurable (L.action hi φ) := by
  have hm {g : ℝ × ℝ → ℝ} (hg : Joint.Compact g) :
      Measurable (fun w : Cylinder => Joint.fibre g w.1 w.2) :=
    hg.1.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hh : Measurable (fun z : Cylinder => L.M hi z.1) := (L.M_meas hi).comp measurable_fst
  exact ((hm (Joint.compact_reaction P φ)).add
    (((Projection.v_meas D).comp measurable_fst |>.div hh).mul
      (hm (Joint.compact_slope φ).weight))).add
      (((Projection.b_meas D P).comp measurable_fst |>.div hh.sqrt).mul
        (hm (Joint.compact (dy (dx φ))).weight))

theorem coefficient_int {g : ℝ × ℝ → ℝ} (hg : Joint.Compact g) {d : Cylinder → ℝ}
    (hd : Integrable d L.spaceTime) {w : Site → ℝ} (hm : Measurable w)
    (hw : ∀ z, z.1 ∈ Icc 0 D.T → ‖w z‖ ≤ C) :
    Integrable (fun z : Cylinder => d z * (w z.1 * Joint.fibre g z.1 z.2)) L.spaceTime := by
  obtain ⟨B,hB⟩ := hg.2.exists_bound_of_continuous hg.1
  have hh : Measurable (fun z : Cylinder => w z.1 * Joint.fibre g z.1 z.2) :=
    (hm.comp measurable_fst).mul
      (hg.1.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine hd.mul_bdd hh.aestronglyMeasurable (c := C*B) ?_
  filter_upwards [L.in_clock] with z hz
  have hc := hw z.1 (Ioc_subset_Icc_self hz)
  rw [norm_mul]
  exact mul_le_mul hc (hB _) (norm_nonneg _) ((norm_nonneg _).trans hc)

theorem action_int (φ : smoothCompactTests) : Integrable (L.action hi φ) L.spaceTime := by
  have h₀ := L.coefficient_int (Joint.compact_reaction P φ) (integrable_const 1)
    (measurable_const (a := (1:ℝ))) (C := 1) (fun _ _ => norm_one.le)
  have h₁ := L.coefficient_int (Joint.compact_slope φ) (L.share_int hi)
    (Projection.v_meas D) (fun _ hz => Projection.v_bound D hz)
  have h₂ := L.coefficient_int (Joint.compact (dy (dx φ))) (L.mixedShare_int hi)
    (Projection.b_meas D P) (fun _ hz => Projection.b_bound D P hz)
  refine ((h₀.fun_add h₁).fun_add h₂).congr (ae_of_all _ fun z => ?_)
  simp only [action,Joint.raw,Joint.fibre,Joint.weighted,share,mixedShare,div_eq_mul_inv]
  ring

theorem conditional_action (φ : smoothCompactTests) :
    ∀ᵐ z ∂base D P μ, (∫ y, L.action hi φ (z,y) ∂L.barycentre z) =
      Joint.generator D P φ z (L.point hi z) := by
  filter_upwards [L.point_ae hi] with z hz
  rw [← hz.2.1]
  exact Joint.average D P φ z _ (L.point_valid hi z)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
