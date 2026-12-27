/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ExponentialFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exhaustion of an open interval by good endpoints

The endpoints can avoid any fixed null set. All boundary estimates
may consequently be made on the given Borel versions, even when the
fundamental theorem of calculus uses other representatives.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d}

theorem Model.good_endpoints (d : Model) {p : ℝ → Prop} (hp : ∀ᵐ y ∂d.factor, p y)
    {K : Set ℝ} (hK : IsCompact K) (hi : K ⊆ d.I) :
    ∃ a ∈ d.I, ∃ b ∈ d.I, a < b ∧ p a ∧ p b ∧ K ⊆ Ioo a b ∧ a ∉ K ∧ b ∉ K := by
  let J := insert d.anchor K
  have hc : IsCompact J := hK.insert _
  have hn : J.Nonempty := ⟨_,mem_insert _ _⟩
  have hs : J ⊆ d.I := insert_subset d.anchor_mem hi
  obtain ⟨u,hu⟩ := hc.exists_isLeast hn
  obtain ⟨v,hv⟩ := hc.exists_isGreatest hn
  obtain ⟨l,r,hl,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.isOpen.mem_nhds (hs hu.1))
  obtain ⟨l',r',hr,hh'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (d.isOpen.mem_nhds (hs hv.1))
  have hl' : Ioo l u ⊆ d.I := (Ioo_subset_Ioo_right hl.2.le).trans hh
  have hr' : Ioo v r' ⊆ d.I := (Ioo_subset_Ioo_left hr.1.le).trans hh'
  obtain ⟨a,ha,ha'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl.1)).ne'
    (ae_restrict_of_ae_restrict_of_subset hl' hp)
  obtain ⟨b,hb,hb'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hr.2)).ne'
    (ae_restrict_of_ae_restrict_of_subset hr' hp)
  have he : K ⊆ Ioo a b := fun _ h => ⟨ha.2.trans_le (hu.2 (mem_insert_of_mem _ h)),
    lt_of_le_of_lt (hv.2 (mem_insert_of_mem _ h)) hb.1⟩
  exact ⟨a,hl' ha,b,hr' hb,(ha.2.trans_le (hu.2 hv.1)).trans hb.1,ha',hb',he,
    fun h => lt_irrefl _ (he h).1,fun h => lt_irrefl _ (he h).2⟩

theorem Potential.endpoints (P : Potential d) {t : ℝ} (ht : t ∈ Icc 0 d.T)
    {p : ℝ → Prop} (hp : ∀ᵐ y ∂d.factor, p y) :
    ∃ a b : ℕ → ℝ, (∀ n, a n ∈ d.I ∧ b n ∈ d.I ∧ a n < b n ∧ p (a n) ∧ p (b n)) ∧
      (∀ y ∈ d.I, ∀ᶠ n in atTop, y ∈ Ioo (a n) (b n)) ∧
      Tendsto (fun n => P.U (t,a n)) atTop atTop ∧
      Tendsto (fun n => P.U (t,b n)) atTop atTop := by
  choose K hK hs hk using fun n : ℕ => P.proper n
  choose a ha b hb he using fun n => d.good_endpoints hp (hK n) (hs n)
  refine ⟨a,b,fun n => ⟨ha n,hb n,(he n).1,(he n).2.1,(he n).2.2.1⟩,fun y hy => ?_,?_,?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.U (t,y)))]
      with n hn
    exact (he n).2.2.2.1 (hk n t ht y hy hn)
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    exact fun n => le_of_not_ge fun h => (he n).2.2.2.2.1 (hk n t ht _ (ha n) h)
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    exact fun n => le_of_not_ge fun h => (he n).2.2.2.2.2 (hk n t ht _ (hb n) h)

end
end LSV.Interval
