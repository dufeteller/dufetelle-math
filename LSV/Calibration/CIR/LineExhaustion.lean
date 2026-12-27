/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootSections

/-!
# One representative on every compact subinterval simultaneously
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


def AxisDomain (i : Axis) : Set ℝ := match i with
  | .price => univ
  | .factor => Ioi 0

def innerRad (n : ℕ) := 1/((n:ℝ)+1)
def outerRad (n : ℕ) := (n:ℝ)+1

theorem cover_line {x : ℝ} (hx : x ∈ AxisDomain i) :
    ∀ᶠ n in atTop, x ∈ Icc (i.left (innerRad n) (outerRad n)) (outerRad n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  have ho : ∀ᶠ n in atTop, x ∈ Icc (-outerRad n) (outerRad n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    apply abs_le.mp
    unfold outerRad
    linarith
  cases i
  · exact ho
  have hp : 0 < x := hx
  filter_upwards [ho,tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)]
    with n hn hn'
  exact ⟨hn'.le,hn.2⟩

theorem cover_panel (i : Axis) (D : Market) (P : Parameters) :
    ∀ᵐ b ∂i.outer D P, ∀ᶠ n in atTop, b ∈ i.panel D (innerRad n) (outerRad n) := by
  have ht : ∀ᵐ b ∂i.outer D P, b.1 ∈ Ioc 0 D.T := by
    cases i
    · exact Measure.quasiMeasurePreserving_fst.ae (D.model P).ae_clock
    exact dates D P
  cases i
  · filter_upwards [ht,Measure.quasiMeasurePreserving_snd.ae
      (show ∀ᵐ y ∂ray, y ∈ Ioi 0 from ae_restrict_mem measurableSet_Ioi)] with b hb hy
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hb.1),
      cover_line (i := .factor) hy] with n hn hn'
    exact ⟨⟨hn.le,hb.2⟩,hn'⟩
  filter_upwards [ht] with b hb
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hb.1),
    cover_line (x := b.2) (i := .price) (mem_univ _)] with n hn hn'
  exact ⟨⟨hn.le,hb.2⟩,hn'⟩

variable {L}
theorem Energy.lines (h : L.Energy i m G) :
    ∀ᵐ b ∂i.outer D P, ∀ a ∈ AxisDomain i, ∀ d ∈ AxisDomain i, a ≤ d →
      Line.Regular (i.sectionAt (L.root i) b) (i.sectionAt G b) a d := by
  have hh (n : ℕ) : ∀ᵐ b ∂i.outer D P,
      innerRad n ≤ D.T → innerRad n < 1 → 2 < outerRad n →
      b ∈ i.panel D (innerRad n) (outerRad n) →
      Line.Regular (i.sectionAt (L.root i) b) (i.sectionAt G b)
        (i.left (innerRad n) (outerRad n)) (outerRad n) := by
    by_cases h₁ : innerRad n ≤ D.T ∧ innerRad n < 1 ∧ 2 < outerRad n
    · have hreg := h.regular (by unfold innerRad; positivity : 0 < innerRad n)
        h₁.1 h₁.2.1 h₁.2.2
      rw [ae_restrict_iff' (i.panel_measurable D _ _)] at hreg
      exact hreg.mono fun _ hb _ _ _ => hb
    exact ae_of_all _ fun _ ht hl hr => (h₁ ⟨ht,hl,hr⟩).elim
  filter_upwards [ae_all_iff.2 hh,cover_panel i D P] with b hb he a ha d hd had
  have ht : ∀ᶠ n : ℕ in atTop, innerRad n < min D.T 1 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (lt_min D.pos one_pos))
  have hr : ∀ᶠ n in atTop, 2 < outerRad n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold outerRad
    linarith
  obtain ⟨n,hn,hp,hq,hl,hu⟩ :=
    (he.and (ht.and (hr.and ((cover_line ha).and (cover_line hd))))).exists
  have hs := hb n (lt_min_iff.mp hp).1.le (lt_min_iff.mp hp).2 hq hn
  have hsub := Icc_subset_Icc hl.1 hu.2
  have hle := Measure.restrict_mono hsub (le_refl (volume : Measure ℝ))
  exact ⟨hs.integrable.mono_set hsub,ae_mono hle hs.equal,hs.ac.mono (by
    rw [uIcc_of_le had,uIcc_of_le (hl.1.trans hl.2)]
    exact hsub),ae_mono hle hs.derivative⟩

end Limit

end Sequence

end
end LSV.Calibration.CIR
