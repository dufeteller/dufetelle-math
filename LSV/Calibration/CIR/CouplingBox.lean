/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingRetention

/-!
# Positive-volume rectangles in a fixed interior-price strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


def times := Icc (1/2:ℝ) 1
def strip := times ×ˢ Wave.prices
def area := (volume : Measure Pt).restrict strip
def dates (d : ℝ) := Icc (1-2*d) (1-d)
def segment (d : ℝ) := Icc (-(d^2)) (d^2)
def rect (d : ℝ) := dates d ×ˢ segment d
def small (d : ℝ) := d ∈ Ioo (0:ℝ) (1/32)

theorem compact : IsCompact strip := isCompact_Icc.prod isCompact_Icc
theorem rect_compact (d : ℝ) : IsCompact (rect d) := isCompact_Icc.prod isCompact_Icc

instance : IsFiniteMeasure area := ⟨by
  rw [area,Measure.restrict_apply_univ]
  exact compact.measure_lt_top⟩

theorem on_strip {z : Pt} (hz : z ∈ strip) :
    z.1 ∈ Icc (0:ℝ) 1 ∧ |z.2| ≤ 1 :=
  ⟨⟨by linarith [hz.1.1],hz.1.2⟩,abs_le.mpr hz.2⟩

theorem floor :
    ∃ b > 0, ∀ z ∈ strip, b ≤ base z := by
  have hh : ContinuousOn base strip :=
    fun z hz => (Wave.base_smooth (on_strip hz).1.1).continuousAt.continuousWithinAt
  have h₀ : (1,0) ∈ strip := by norm_num [strip,times,Wave.prices]
  obtain ⟨z,hz,hb⟩ := compact.exists_isMinOn ⟨_,h₀⟩ hh
  exact ⟨_,base_pos (on_strip hz).1.1 z.2,fun _ hu => hb hu⟩

theorem active_dates (hd : small d) (hu : t ∈ dates d) :
    t ∈ active ∧ span t ∈ Icc d (2*d) := by
  have hh : t ∈ active := ⟨by linarith [hd.2,hu.1],by linarith [hd.1,hu.2]⟩
  rw [span,ite_eq_left hh]
  exact ⟨hh,by constructor <;> linarith [hu.1,hu.2]⟩

theorem rect_core (hd : small d) (hu : t ∈ dates d) (hx : x ∈ segment d) :
    x ∈ core t := by
  have hh := pow_le_pow_left₀ hd.1.le (active_dates hd hu).2.1 2
  exact ⟨(neg_le_neg hh).trans hx.1,hx.2.trans hh⟩

theorem substrip (hd : small d) : rect d ⊆ strip := by
  rintro ⟨t,x⟩ ⟨hu,hx⟩
  have ha := (active_dates hd hu).1
  have he := rect_core hd hu hx
  have hw := (width_small t).2
  exact ⟨⟨by linarith [ha.1],ha.2.le⟩,⟨by linarith [he.1],by linarith [he.2]⟩⟩

theorem dates_length (hd : small d) : volume.real (dates d) = d := by
  rw [dates,Real.volume_real_Icc,max_eq_left (by linarith [hd.1])]
  ring

theorem segment_length (d : ℝ) : volume.real (segment d) = 2*d^2 := by
  rw [segment,Real.volume_real_Icc,max_eq_left (by nlinarith)]
  ring

theorem rect_volume (hd : small d) : volume.real (rect d) = 2*d^3 := by
  change (volume.prod volume).real (dates d ×ˢ segment d) = _
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
    dates_length hd,segment_length]
  ring

theorem ae_rect (hd : small d) {P : Pt → Prop} (hp : ∀ᵐ z ∂area, P z) :
    ∃ z ∈ rect d, P z := by
  have hi := ae_mono (Measure.restrict_mono (substrip hd) (le_refl volume)) hp
  have hh : volume (rect d) ≠ 0 := by
    intro he
    have hu := rect_volume hd
    rw [measureReal_def,he,ENNReal.toReal_zero] at hu
    have := hd.1
    exact (by positivity : 0 < 2*d^3).ne hu
  have : NeZero (volume.restrict (rect d)) := ⟨by
    intro h
    apply hh
    simpa using congrArg (fun m : Measure Pt => m univ) h⟩
  obtain ⟨z,hz,h⟩ := ((ae_restrict_mem (rect_compact d).measurableSet).and hi).exists
  exact ⟨z,hz,h⟩

end Coupling

end
end LSV.Calibration.CIR
