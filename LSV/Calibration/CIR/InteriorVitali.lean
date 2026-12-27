/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorMean
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# A Vitali enlargement for arbitrary backward parabolic cylinders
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

abbrev Window := Pt × ℝ
def window (w : Window) := rect w.1 w.2
def wide (w : Window) := rect (w.1.1 + 4*w.2^2,w.1.2) (5*w.2)

variable {a b : Window}

theorem contains (ha : 0 < a.2) (_hb : 0 < b.2)
    (hi : (window a ∩ window b).Nonempty) (hr : a.2 ≤ 2*b.2) :
    window a ⊆ wide b := by
  obtain ⟨x,⟨⟨h₁,h₂⟩,h₃,h₄⟩,⟨h₅,h₆⟩,h₇,h₈⟩ := hi
  rintro y ⟨⟨h₉,h₁₀⟩,h₁₁,h₁₂⟩
  have hh := pow_le_pow_left₀ ha.le hr 2
  simp only [wide,rect,mem_prod,mem_Icc]
  constructor <;> constructor <;> linarith

theorem window_mass (ha : 0 < a.2) :
    volume (window a) = ENNReal.ofReal (2*a.2^3) := by
  rw [← rect_measure a.1 ha,Measure.real_def,ENNReal.ofReal_toReal
    (rect_compact a.1 a.2).measure_lt_top.ne]
  rfl

theorem wide_mass (ha : 0 < a.2) : volume (wide a) = 125 * volume (window a) := by
  rw [window_mass ha,wide,← ENNReal.ofReal_toReal
    (rect_compact (a.1.1+4*a.2^2,a.1.2) (5*a.2)).measure_lt_top.ne,
    ← Measure.real_def,rect_measure _ (by positivity),
    show (2:ℝ)*(5*a.2)^3 = 125*(2*a.2^3) by ring,ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem select (S : Set Window) (hs : ∀ a ∈ S, a.2 ∈ Ioc (0:ℝ) 1) :
    ∃ D : Set Window, D ⊆ S ∧ D.Countable ∧
      Pairwise (Function.onFun Disjoint (fun a : D => window a)) ∧
      ∀ a ∈ S, window a ⊆ ⋃ b : D, wide b := by
  obtain ⟨D,hd,hdis,h⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    window S Prod.snd 2 (by norm_num) (fun a ha => (hs a ha).1.le)
    1 (fun a ha => (hs a ha).2) (fun a ha =>
      ⟨a.1,⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,
        sub_le_self _ (hs a ha).1.le,le_add_of_nonneg_right (hs a ha).1.le⟩)
  have he : Pairwise (Function.onFun Disjoint (fun a : D => window a)) :=
    fun a b hab => hdis a.property b.property (fun e => hab (Subtype.ext e))
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume)
    (fun a : D => (rect_compact a.val.1 a.val.2).measurableSet) he
  have hu : ∀ a : D, 0 < volume (window a) := by
    intro a
    have hh := (hs a.val (hd a.property)).1
    rw [window_mass hh]
    positivity
  have hd' : D.Countable := by
    have ht : (univ : Set D).Countable := hc.mono fun a _ => hu a
    exact Set.countable_coe_iff.mp (Set.countable_univ_iff.mp ht)
  refine ⟨D,hd,hd',he,?_⟩
  intro a ha
  obtain ⟨b,hb,hi,hr⟩ := h a ha
  exact (contains (hs _ ha).1 (hs _ (hd hb)).1 hi hr).trans
    (subset_iUnion (fun b : D => wide b) ⟨b,hb⟩)

end InteriorLp

end
end LSV.Calibration.CIR
