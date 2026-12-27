/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceGrowth

/-!
# Positivity of the unnormalised variance tilt

The reciprocal estimate is deduced from the anchor and the ratio
hypothesis with reversed arguments. The resulting lower bound depends
on the reference fibre and the test, and will not be used in the limit.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {t : ℝ}

theorem Bounds.reciprocal_majorant (B : Bounds P D) (ht : t ∈ Icc 0 d.T) :
    ∃ K : ℝ → ℝ, Measurable K ∧ ∀ x : ℝ, ∀ y ∈ d.I, (d.V (t,x,y))⁻¹ ≤ K y := by
  obtain ⟨C,hC,h⟩ := B.powers B.h B.one_lt B.lt_max
  obtain ⟨L,hL,hl⟩ := d.normalized
  refine ⟨fun y => (1+C*(P.R (t,d.anchor)+P.R (t,y)))*L,?_,?_⟩
  · have hm : Measurable (fun y => P.R (t,y)) :=
      P.mR.comp (measurable_const.prodMk measurable_id)
    exact (measurable_const.add (measurable_const.mul (measurable_const.add hm))).mul_const _
  intro x y hy
  have ha := d.V_pos t ht x d.anchor d.anchor_mem
  have hv := d.V_pos t ht x y hy
  have he := (le_add_of_nonneg_left (Real.rpow_nonneg
    (d.eta_pos t ht x d.anchor d.anchor_mem).le (-2*B.h))).trans
      (h t ht x d.anchor d.anchor_mem y hy)
  have hr : d.V (t,x,d.anchor) / d.V (t,x,y) ≤ 1+C*(P.R (t,d.anchor)+P.R (t,y)) := by
    rcases le_total (d.V (t,x,d.anchor) / d.V (t,x,y)) 1 with h' | h'
    · exact h'.trans (le_add_of_nonneg_right
        (mul_pos hC (add_pos (P.R_pos ht d.anchor_mem) (P.R_pos ht hy))).le)
    exact ((self_le_rpow_of_one_le h' B.one_lt.le).trans he).trans (le_add_of_nonneg_left zero_le_one)
  have hh := mul_le_mul hr (hl t ht x).2 (inv_pos.mpr ha).le ((div_pos ha hv).le.trans hr)
  exact le_trans (le_of_eq (by field_simp)) hh

theorem Bounds.variance_slow (B : Bounds P D) (ht : t ∈ Icc 0 d.T) (x : ℝ) :
    P.Slow t (fun y => d.V (t,x,y)) := by
  obtain ⟨K,_,hk⟩ := B.variance_growth
  exact Potential.Slow.of_power ht
    (d.mV.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) B.one_lt.le
    (K := K) (d.ae_factor.mono fun y hy => hk (t,x,y) ⟨ht,hy⟩)

def Model.rawWeight (d : Model) (t : ℝ) (z : smoothCompactTests) (w : ℝ × ℝ) :=
  d.V (t,w) * exp (z w)

theorem Bounds.rawWeight_slow (B : Bounds P D) (ht : t ∈ Icc 0 d.T)
    (z : smoothCompactTests) (x : ℝ) :
    P.Slow t (fun y => d.rawWeight t z (x,y)) := by
  obtain ⟨C,h⟩ := z.property.2.exists_bound_of_continuous z.property.1.continuous
  refine (B.variance_slow ht x).mul (Potential.Slow.bounded P ht
    (z.property.1.continuous.measurable.comp (measurable_const.prodMk measurable_id)).exp
    (C := exp C) ?_)
  filter_upwards with y
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (h (x,y)))

theorem Fibre.rawWeight_lower (m : Fibre P) (B : Bounds P D) (z : smoothCompactTests) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c ≤ ∫ y, d.rawWeight m.t z (x,y) ∂m.law := by
  obtain ⟨K,hK,h⟩ := B.reciprocal_majorant m.ht
  obtain ⟨C,hC⟩ := z.property.2.exists_bound_of_continuous z.property.1.continuous
  have hm : Measurable (fun y => exp (-K y - C)) := (hK.neg.sub_const C).exp
  have hl (x : ℝ) : ∀ᵐ y ∂m.law, exp (-K y - C) ≤ d.rawWeight m.t z (x,y) := by
    filter_upwards [m.supported] with y hy
    have hv := d.V_pos _ m.ht x y hy
    have he : exp (-K y) ≤ d.V (m.t,x,y) := by
      rw [exp_neg,inv_le_comm₀ (exp_pos _) hv]
      exact (h x y hy).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    rw [sub_eq_add_neg,exp_add]
    exact mul_le_mul he (exp_le_exp.mpr (abs_le.mp (hC (x,y))).1) (exp_pos _).le hv.le
  have hi (x : ℝ) := m.integrable_slow (B.rawWeight_slow m.ht z x)
  have hk : Integrable (fun y => exp (-K y - C)) m.law := by
    apply (hi 0).mono' hm.aestronglyMeasurable
    filter_upwards [hl 0] with y hy
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact hy
  exact ⟨_,integral_exp_pos hk,fun x => integral_mono_ae hk (hi x) (hl x)⟩

end
end LSV.Interval
