/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceProjection
import LSV.Interval.SpatialDerivatives
import LSV.Interval.FactorGrowth
import LSV.Interval.FibreIntegration

/-!
# Integrable price envelopes for weighted tests

A single majorant depending only on the factor is kept through products.
It need not be uniform in the dimension or in the parameter.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {t : ℝ} {f g : ℝ × ℝ → ℝ}

structure Potential.PriceSlow (P : Potential d) (t : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable f
  majorant : ∃ K : ℝ → ℝ, P.Slow t K ∧
    ∀ᵐ x ∂volume, ∀ᵐ y ∂d.factor, |f (x,y)| ≤ K y

namespace Potential.PriceSlow

theorem bound (m : Fibre P) (h : P.PriceSlow m.t f) : PriceBound m.law f := by
  obtain ⟨K,hK,hm⟩ := h.majorant
  exact ⟨h.meas,K,m.integrable_slow hK,hm.mono fun _ hx => m.ac.ae_le hx⟩

theorem add (h : P.PriceSlow t f) (k : P.PriceSlow t g) :
    P.PriceSlow t (fun z => f z + g z) := by
  obtain ⟨K,hK,hm⟩ := h.majorant
  obtain ⟨L,hL,hn⟩ := k.majorant
  refine ⟨h.meas.add k.meas,_,hK.add hL,?_⟩
  filter_upwards [hm,hn] with x hx hx'
  filter_upwards [hx,hx'] with y hy hy'
  exact (abs_add_le _ _).trans (add_le_add hy hy')

theorem mul (h : P.PriceSlow t f) (k : P.PriceSlow t g) :
    P.PriceSlow t (fun z => f z * g z) := by
  obtain ⟨K,hK,hm⟩ := h.majorant
  obtain ⟨L,hL,hn⟩ := k.majorant
  refine ⟨h.meas.mul k.meas,_,hK.mul hL,?_⟩
  filter_upwards [hm,hn] with x hx hx'
  filter_upwards [hx,hx'] with y hy hy'
  rw [abs_mul]
  exact mul_le_mul hy hy' (abs_nonneg _) ((abs_nonneg _).trans hy)

theorem test (P : Potential d) (ht : t ∈ Icc 0 d.T) (z : smoothCompactTests) :
    P.PriceSlow t z.val := by
  obtain ⟨C,h⟩ := z.property.2.exists_bound_of_continuous z.property.1.continuous
  exact ⟨z.property.1.continuous.measurable,_,Slow.const P ht C,
    ae_of_all _ fun x => ae_of_all _ fun y => h (x,y)⟩

theorem exp_test (P : Potential d) (ht : t ∈ Icc 0 d.T) (z : smoothCompactTests) :
    P.PriceSlow t (fun w => exp (z w)) := by
  obtain ⟨C,h⟩ := z.property.2.exists_bound_of_continuous z.property.1.continuous
  refine ⟨z.property.1.continuous.measurable.exp,_,Slow.const P ht (exp C),
    ae_of_all _ fun x => ae_of_all _ fun y => ?_⟩
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (h (x,y)))

theorem variance (B : Bounds P D) (ht : t ∈ Icc 0 d.T) :
    P.PriceSlow t (fun w => d.V (t,w)) := by
  obtain ⟨C,hC,h⟩ := B.variance_growth
  refine ⟨d.mV.comp (measurable_const.prodMk measurable_id),_,
    (Slow.const P ht 1).add ((Slow.R P ht).const_mul ht C),ae_of_all _ fun x => ?_⟩
  filter_upwards [d.ae_factor] with y hy
  rcases le_total |d.V (t,x,y)| 1 with h' | h'
  · exact h'.trans (le_add_of_nonneg_right (mul_pos hC (P.R_pos ht hy)).le)
  exact ((self_le_rpow_of_one_le h' B.one_lt.le).trans (h (t,x,y) ⟨ht,hy⟩)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem log_slope {B : Bounds P D} (ht : t ∈ Icc 0 d.T)
    (hg : ∀ᵐ x ∂volume, B.Good t x) :
    P.PriceSlow t (fun w => D.l (t,w)) := by
  refine ⟨D.ml.comp (measurable_const.prodMk measurable_id),_,
    (Slow.const P ht 1).add ((Slow.R P ht).const_mul ht (2*B.C)),?_⟩
  filter_upwards [hg] with x hx
  filter_upwards [hx.2.2] with y hy
  have he := (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hy
  nlinarith [sq_abs (D.l (t,x,y)),sq_nonneg (|D.l (t,x,y)|-1)]

end Potential.PriceSlow
end
end LSV.Interval
