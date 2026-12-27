/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LineExhaustion

/-!
# Measurable representatives and agreement with the physical roots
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


def continuousRoot (L : F.Limit) (i : Axis) (G : Cylinder → ℝ) (z : Cylinder) :=
  Line.rep (i.sectionAt (L.root i) (i.sweep z).1) (i.sectionAt G (i.sweep z).1) (i.sweep z).2

variable {L}
namespace Energy
variable (h : L.Energy i m G)
include h

theorem measurable_rep : Measurable (L.continuousRoot i G) :=
  (Line.rep_measurable ((L.root_measurable i).comp i.sweep.measurable)
    (h.weak.measurable.comp i.sweep.measurable)).comp i.sweep.measurable

theorem sections :
    ∀ᵐ b ∂i.outer D P, ∀ᵐ x ∂i.inner,
      i.sectionAt (L.root i) b x = Line.rep (i.sectionAt (L.root i) b) (i.sectionAt G b) x ∧
      HasDerivAt (Line.rep (i.sectionAt (L.root i) b) (i.sectionAt G b)) (i.sectionAt G b x) x := by
  filter_upwards [h.lines] with b hb
  have hh (n : ℕ) := by
    have h₁ : i.left (innerRad n) (outerRad n) ∈ AxisDomain i := by
      cases i
      · exact mem_univ _
      exact show 0 < 1/((n:ℝ)+1) by positivity
    have h₂ : outerRad n ∈ AxisDomain i := by
      cases i
      · exact mem_univ _
      exact show 0 < (n:ℝ)+1 by positivity
    have hle : i.left (innerRad n) (outerRad n) ≤ outerRad n := by
      cases i
      · change -((n:ℝ)+1) ≤ _
        unfold outerRad
        linarith [(Nat.cast_nonneg (α := ℝ) n)]
      change 1/((n:ℝ)+1) ≤ (n:ℝ)+1
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    have hk := hb _ h₁ _ h₂ hle
    have he := (Eventually.and hk.equal hk.derivative)
    rw [← i.inner_eq (show 0 < innerRad n by unfold innerRad; positivity),
      ae_restrict_iff' measurableSet_Icc] at he
    exact he
  have hi : ∀ᵐ x ∂i.inner, x ∈ AxisDomain i := by
    cases i
    · exact ae_of_all _ fun _ => mem_univ _
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hi,ae_all_iff.2 hh] with x hx h'
  obtain ⟨n,hn⟩ := (cover_line hx).exists
  exact h' n hn

theorem agrees : L.root i =ᵐ[(D.model P).cylinder] L.continuousRoot i G := by
  have hp := i.preserve D P
  rw [← hp.map_eq]
  refine (ae_map_iff hp.measurable.aemeasurable
    (measurableSet_eq_fun (L.root_measurable i) h.measurable_rep)).2 ?_
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun ((L.root_measurable i).comp hp.measurable)
      (h.measurable_rep.comp hp.measurable))).2 ?_
  filter_upwards [h.sections] with b hb
  filter_upwards [hb] with x hx
  simpa only [continuousRoot,Axis.twice,Axis.sectionAt,Function.comp_apply] using hx.1

end Energy

end Limit

end Sequence

end
end LSV.Calibration.CIR
