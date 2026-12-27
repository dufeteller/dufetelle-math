/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorSmear

/-!
# Removing spatial weights after a differentiable change of coordinates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open ProbabilityTheory
variable {n : ℕ} {p z : Cell} {C O : Set Point} {δ : ℝ}

variable {Q : Kernel ℝ Cell} [IsMarkovKernel Q] {w : Point → ℝ} {a : Cell → Cell}


theorem slab_le (T R : ℝ) : slab T R ≤ (volume : Measure Point) :=
  Measure.prod_mono Measure.restrict_le_self
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)

omit [IsMarkovKernel Q] in
theorem remove {w : ℕ → Point → ℝ} (ha : Measurable a)
    (hw : ∀ n, Measurable (w n)) (hc : ∀ᵐ p ∂law T Q, ∃ n, 0 < w n p)
    (ht : ∀ n, target T Q (w n) a ≪ (volume : Measure Point)) :
    (law T Q).map (lift a) ≪ (volume : Measure Point) := by
  refine Measure.AbsolutelyContinuous.mk fun E hE he => ?_
  have hl (n : ℕ) : ∀ᵐ p ∂law T Q, ¬ (0 < w n p ∧ lift a p ∈ E) := by
    have hh := ht n he
    rw [target,Measure.map_apply (lift_meas ha) hE,
      withDensity_apply_eq_zero (hw n).ennreal_ofReal] at hh
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) hh
    obtain ⟨h,h'⟩ := not_not.mp hp
    exact ⟨(ENNReal.ofReal_pos.mpr h).ne',h'⟩
  rw [Measure.map_apply (lift_meas ha) hE]
  suffices hh : ∀ᵐ p ∂law T Q, lift a p ∉ E by simpa only [ae_iff,not_not] using! hh
  filter_upwards [hc,ae_all_iff.mpr hl] with p hp hn
  obtain ⟨n,h⟩ := hp
  exact fun h' => hn n ⟨h,h'⟩

theorem coordinates {m : Measure Point} (ha : Measurable a) {E : Set Point}
    (h : ∀ᵐ z ∂m, z ∈ E) (hd : DifferentiableOn ℝ (lift a) E)
    (ht : m.map (lift a) ≪ (volume : Measure Point)) :
    m ≪ (volume : Measure Point) := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hb => ?_
  let : (volume : Measure Cell).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  let : (volume : Measure Point).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Cell)
  have hh := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hd.mono (inter_subset_left (t := B))) (measure_mono_null inter_subset_right hb)
  obtain ⟨S,hs,hm,hz⟩ := exists_measurable_superset_of_null (ht hh)
  rw [Measure.map_apply (lift_meas ha) hm] at hz
  have he : ∀ᵐ p ∂m, lift a p ∉ S := by simpa only [ae_iff,not_not] using! hz
  have hf : ∀ᵐ p ∂m, p ∉ B := (h.and he).mono fun p hp hb' =>
    hp.2 (hs ⟨p,⟨hp.1,hb'⟩,rfl⟩)
  simpa only [ae_iff,not_not] using! hf

end InteriorDensity


end
end LSV.Calibration.CIR
