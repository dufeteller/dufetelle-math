/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityDensity

/-!
# Testing the two marginals with the common density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {J J' L : Measure (α × α)} {k : α × α → ℝ}


def difference (p : α → ℝ) (z : α × α) := p z.1 - p z.2
def forward (p : α → ℝ) (z : α × α) := p z.1 * (1-p z.2)
def backward (p : α → ℝ) (z : α × α) := (1-p z.1) * p z.2

theorem difference_int [IsFiniteMeasure J] (hp : Measurable p) (hr : ∀ x, p x ∈ Icc 0 1) :
    Integrable (difference p) J ∧ (∫ z, difference p z ∂J) =
      (∫ x, p x ∂J.fst) - ∫ x, p x ∂J.snd := by
  have hi {f : α × α → α} (hf : Measurable f) :
      Integrable (fun z => p (f z)) J := by
    refine (integrable_const (1:ℝ)).mono' (hp.comp hf).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => (Real.norm_of_nonneg (hr _).1).le.trans (hr _).2
  refine ⟨(hi measurable_fst).sub (hi measurable_snd),?_⟩
  unfold difference
  rw [Measure.fst,Measure.snd,integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hp.aestronglyMeasurable,
    integral_sub (hi measurable_fst) (hi measurable_snd)]

/-- A symmetric covariance identity gives identical signed tests of the two
orientations. Subtraction is the integral of a square, even if L is infinite. -/
theorem square_zero [IsFiniteMeasure J] [IsFiniteMeasure J']
    (hp : Measurable p) (hr : ∀ x, p x ∈ Icc 0 1)
    (hu : tilt L (forward p) = J) (hv : tilt L (backward p) = J')
    (hf : J.fst = J'.fst) (hs : J.snd = J'.snd) :
    ∀ᵐ z ∂L, p z.1 = p z.2 := by
  have ha : Measurable (forward p) := by unfold forward; fun_prop
  have hb : Measurable (backward p) := by unfold backward; fun_prop
  have hx (z) : 0 ≤ forward p z := mul_nonneg (hr _).1 (sub_nonneg.mpr (hr _).2)
  have hy (z) : 0 ≤ backward p z := mul_nonneg (sub_nonneg.mpr (hr _).2) (hr _).1
  obtain ⟨hi,he⟩ := difference_int (J := J) hp hr
  obtain ⟨hj,hg⟩ := difference_int (J := J') hp hr
  rw [hf,hs,← hg,← hu,← hv,tilt_integral ha hx,tilt_integral hb hy] at he
  rw [← hu,tilt_int ha hx] at hi
  rw [← hv,tilt_int hb hy] at hj
  have hz : (fun z => forward p z*difference p z - backward p z*difference p z) =
      fun z => (p z.1-p z.2)^2 := by
    funext z
    unfold forward backward difference
    ring
  have hk : Integrable (fun z => (p z.1-p z.2)^2) L := hz ▸ hi.sub hj
  have ht := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _) hk).mp
    (by rw [← hz,integral_sub hi hj,he,sub_self])
  filter_upwards [ht] with z h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)


end Rigidity

end
end LSV.Calibration.CIR
