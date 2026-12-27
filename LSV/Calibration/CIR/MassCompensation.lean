/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StrongTimeScore

/-!
# The sequence of compensated radii in Theorem 3(i)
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


def massCost (L : F.Limit) (S : Strip D) (r : ℝ) :=
  ∫ z, F.q.q z * L.residual r z^2 ∂S.area

theorem loss_le_mass (L : F.Limit) (S : Strip D) (r : ℝ) :
    (∫ z, L.lossDensity r z ∂S.area) ≤ L.massCost S r := by
  obtain ⟨l,b,_,hb,hq⟩ := S.prices F
  have hf := ae_mono (S.le_base P) L.fibres
  refine integral_mono_ae (L.loss_integrable S r) ?_ (Eventually.mono hf fun _ h =>
    (h.loss_bounds r).2)
  refine (integrable_const (b*(1+bonus P.ν)^2)).mono'
    (F.q.measurable.mul ((L.residual_measurable r).pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [S.ae,hf] with z hz h
  have := h.positive
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul (hq _ hz).2 ?_ (sq_nonneg _) hb.le
  obtain ⟨hl,hu⟩ := (h.retention r).2
  exact sq_le_sq' (by linarith) (by linarith [bonus_pos P.positive])

/-- Condition (C). The sequence can depend on the strip. -/
def MassCompensation (L : F.Limit) (S : Strip D) : Prop :=
  ∃ (C : ℝ) (s : ℕ → ℝ), Tendsto s atTop (𝓝[>] 0) ∧
    ∀ᶠ n in atTop, L.massCost S (s n) ≤ C*(s n)^2

theorem MassCompensation.small_cuts (hc : L.MassCompensation S)
    (hg : L.Energy .price .weighted G) : L.SmallCuts S := by
  obtain ⟨C,s,hs,hc⟩ := hc
  intro B hb ε he
  have ht := ((hg.budget_decay S B).const_mul (3*B*C)).comp hs
  simp only [remainder,mul_zero] at ht
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
  obtain ⟨n,⟨hr,hr'⟩,hn,hp⟩ :=
    ((hs.eventually ha).and (hc.and (ht.eventually (gt_mem_nhds he)))).exists
  have hw := hg.control hr (hg.slope_integrable S hr hr')
  refine ⟨s n,hr,slopeAt P G (s n),hw,?_⟩
  have hh := (L.loss_le_mass S (s n)).trans hn
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 3*B)) (hw.budget_nonneg hb hr)).trans ?_
  refine le_trans (le_of_eq ?_) (le_of_lt hp)
  simp only [Function.comp_apply,speed,slopeAt]
  ring

open LSV.Interval.Clock
theorem WeakSolution.strong_compensated.{u} {Q : ProbabilityMeasure (Paths D.T)}
    (hs : L.WeakSolution Q) (hr : D.Spatial K) (he : StripEnergy D P F.q.q L.p .weighted)
    (hc : ∀ S : Strip D, L.MassCompensation S) (c : Convention D) :
    Unique.{u} L Q c ∧ StronglyRealizable.{u} L Q c := by
  obtain ⟨G,hg⟩ := L.energy_fields he .price
  exact hs.of_small_cuts hr (fun S => (hc S).small_cuts hg) c
end Limit

end Sequence

end
end LSV.Calibration.CIR
