/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorVitali

/-!
# A weak maximal inequality for backward cylinders inside the unit box
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

def Exceptional (f : Field) (t : ℝ) (E : Set Pt) : Prop :=
  ∀ z r, 0 < r → r ≤ 1 → rect z r ⊆ box 1 →
    t*volume.real (rect z r) ≤ ∫ w in rect z r, f w → rect z r ⊆ E

theorem weak_type (hf : Bdd f) (hn : ∀ w, 0 ≤ f w) (ht : 0 < t) :
    ∃ E : Set Pt, MeasurableSet E ∧ Exceptional f t E ∧ volume E ≠ ∞ ∧
      t*volume.real E ≤ 125*(∫ w in box 1, f w) := by
  let S := {a : Window | a.2 ∈ Ioc (0:ℝ) 1 ∧ window a ⊆ box 1 ∧
    t*volume.real (window a) ≤ ∫ w in window a, f w}
  obtain ⟨D,hd,hc,hdis,h⟩ := select S (fun _ ha => ha.1)
  have := hc.to_subtype
  let E := ⋃ b : D, wide b
  have he : MeasurableSet E := MeasurableSet.iUnion fun _ => (rect_compact _ _).measurableSet
  refine ⟨E,he,fun z r hr hr' hs hh => h (z,r) ⟨⟨hr,hr'⟩,hs,hh⟩,?_⟩
  let F (z : Pt) := ENNReal.ofReal (f z)
  have hu (b : D) : ENNReal.ofReal t * volume (wide b) ≤
      125 * ∫⁻ w in window b, F w := by
    obtain ⟨hh,_,hi⟩ := hd b.property
    rw [wide_mass hh.1,mul_left_comm]
    apply mul_le_mul_right
    have hm := ENNReal.ofReal_le_ofReal hi
    rw [window,ENNReal.ofReal_mul ht.le,Measure.real_def,ENNReal.ofReal_toReal
      (rect_compact b.val.1 b.val.2).measure_lt_top.ne,
      ofReal_integral_eq_lintegral_ofReal (on_compact hf (rect_compact _ _))
        (ae_of_all _ hn)] at hm
    exact hm
  have hb : ENNReal.ofReal t * volume E ≤ 125 * ∫⁻ w in box 1, F w := by
    refine le_trans (mul_le_mul_right (measure_iUnion_le (fun b : D => wide b)) _) ?_
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum hu) ?_
    rw [ENNReal.tsum_mul_left,← lintegral_iUnion (s := fun b : D => window b)
      (fun _ => (rect_compact _ _).measurableSet) hdis]
    exact mul_le_mul_right (lintegral_mono' (Measure.restrict_mono_set _
      (iUnion_subset fun b => (hd b.property).2.1)) (le_refl F)) _
  have hx : (∫⁻ w in box 1, F w) = ENNReal.ofReal (∫ w in box 1, f w) :=
    (ofReal_integral_eq_lintegral_ofReal (hf.on_box 1) (ae_of_all _ hn)).symm
  rw [hx] at hb
  constructor
  · intro hn'
    rw [hn',ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at hb
    exact (by finiteness : 125 * ENNReal.ofReal (∫ w in box 1, f w) ≠ ∞) (top_le_iff.mp hb)
  have hh := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg hn)] at hh
  norm_num at hh
  exact hh

end InteriorLp

end
end LSV.Calibration.CIR
