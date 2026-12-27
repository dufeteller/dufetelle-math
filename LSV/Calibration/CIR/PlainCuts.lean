/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CutComparison

/-!
# Vanishing product of the approximation costs under (1.4)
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

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}


def slopeAt (P : Parameters) (G : Cylinder → ℝ) (r : ℝ) :=
  slopeField (multiplier P r) G

def remainder (m : Mode) (P : Parameters) : ℝ :=
  match m with
  | .plain => 1+bonus P.ν
  | .weighted => 0

theorem overhead_decay (m : Mode) (P : Parameters) :
    Tendsto (fun r => speed m r * overhead P r) (𝓝[>] 0) (𝓝 (remainder m P)) := by
  cases m with
  | plain =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hh : 0 < r := hr
    simp only [remainder,speed,overhead]
    field_simp
  | weighted =>
    have ht := (speed_limit .plain).mul_const (1+bonus P.ν)
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hh : 0 < r := hr
    simp only [speed,overhead]
    field_simp

theorem Energy.budget_decay (h : L.Energy .price m G) (S : Strip D) (B : ℝ) :
    Tendsto (fun r => speed m r * slopeBudget P S B r (slopeAt P G r))
      (𝓝[>] 0) (𝓝 (6*B*(S.area.real univ * remainder m P))) := by
  have ht := (speed_limit m).add (((h.slope_decay S).add
    ((overhead_decay m P).const_mul (S.area.real univ))).const_mul (6*B))
  simp only [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  unfold slopeBudget slopeAt
  ring

theorem plain_cuts (L : F.Limit) (he : StripEnergy D P F.q.q L.p .plain) (S : Strip D) :
    L.SmallCuts S := by
  obtain ⟨G,hg⟩ := L.energy_fields he .price
  obtain ⟨H,hh⟩ := L.energy_fields he .factor
  intro B _ ε hε
  have ht := ((hh.loss_limit S).const_mul (3*B)).mul (hg.budget_decay S B)
  rw [mul_zero,zero_mul] at ht
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
  obtain ⟨r,⟨hr,hs⟩,hp⟩ := (ha.and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨r,hr,slopeAt P G r,hg.control hr (hg.slope_integrable S hr hs),?_⟩
  refine le_trans (le_of_eq ?_) (le_of_lt hp)
  simp only [speed]
  field_simp
end Limit

end Sequence

end
end LSV.Calibration.CIR
