/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SlowGrowth
import LSV.Interval.Conditioning

/-!
# Consequences of the coefficient assumptions on good factor sections

A power controlled by R is subexponential in U. The same holds for
the two weak derivatives in the factor direction. No derivative of
the drift, or separate derivative of correlation, is required.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {t x : ℝ} {f : ℝ → ℝ}

theorem Potential.Slow.of_power (ht : t ∈ Icc 0 d.T) (hm : Measurable f)
    {r K : ℝ} (hr : 1 ≤ r) (h : ∀ᵐ y ∂d.factor, |f y|^r ≤ K * P.R (t,y)) :
    P.Slow t f := by
  apply ((const P ht 1).add ((R P ht).const_mul ht K)).mono hm
  filter_upwards [h] with y hy
  refine le_trans ?_ (le_abs_self _)
  have he := (Real.rpow_nonneg (abs_nonneg _) _).trans hy
  rcases le_total |f y| 1 with h' | h'
  · exact h'.trans (le_add_of_nonneg_right he)
  exact ((Real.self_le_rpow_of_one_le h' hr).trans hy).trans (le_add_of_nonneg_left zero_le_one)

theorem Potential.Slow.of_sq (ht : t ∈ Icc 0 d.T) (hm : Measurable f)
    {g : ℝ → ℝ} (hg : P.Slow t g) (h : ∀ᵐ y ∂d.factor, f y ^ 2 ≤ g y) :
    P.Slow t f := by
  apply ((const P ht 1).add hg).mono hm
  filter_upwards [h] with y hy
  refine le_trans ?_ (le_abs_self _)
  nlinarith [sq_abs (f y),sq_nonneg (|f y|-1)]

namespace Bounds

def Good (B : Bounds P D) (t x : ℝ) :=
  SectionDerivative d.I (fun y => d.eta (t,x,y)^2) (fun y => D.aY (t,x,y)) ∧
  SectionDerivative d.I (fun y => d.rho (t,x,y)*d.eta (t,x,y)*sqrt (d.V (t,x,y)))
    (fun y => D.kY (t,x,y)) ∧
  ∀ᵐ y ∂d.factor, D.drift (t,x,y)^2 + D.mixed (t,x,y)^2 + D.l (t,x,y)^2 ≤
    (2*B.C)*P.R (t,y)

theorem good_sections (B : Bounds P D) :
    ∀ᵐ t ∂d.clock, ∀ᵐ x ∂volume, B.Good t x := by
  have hd : MeasurableSet d.domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)
  have ht := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) ((ae_restrict_iff' hd).mp B.entropy)
  filter_upwards [ae_restrict_of_ae ht,D.factor,ae_restrict_mem measurableSet_Icc] with t h hf ht'
  have hx := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) h
  filter_upwards [hx,hf] with x hh hh'
  refine ⟨hh'.1,hh'.2,?_⟩
  filter_upwards [d.ae_factor,ae_restrict_of_ae hh] with y hy hg
  have hu := hg ⟨ht',hy⟩ y hy
  change (|d.b (t,x,y)| + d.eta (t,x,y)^2)^B.h + D.drift (t,x,y)^2 + D.mixed (t,x,y)^2 +
    d.V (t,x,y)/d.V (t,x,y)*D.l (t,x,y)^2 ≤ B.C * (P.R (t,y)+P.R (t,y)) at hu
  rw [div_self (d.V_pos _ ht' _ _ hy).ne',one_mul] at hu
  linarith [Real.rpow_nonneg (by positivity : 0 ≤ |d.b (t,x,y)| + d.eta (t,x,y)^2) B.h]

variable (B : Bounds P D) (ht : t ∈ Icc 0 d.T)

include B ht in
theorem basic_growth (x : ℝ) :
    P.Slow t (fun y => d.b (t,x,y)) ∧ P.Slow t (fun y => d.eta (t,x,y)^2) ∧
    P.Slow t (fun y => d.eta (t,x,y)) ∧ P.Slow t (fun y => sqrt (d.V (t,x,y))) ∧
    P.Slow t (fun y => d.rho (t,x,y)) := by
  have hm : Measurable (fun y : ℝ => (t,x,y)) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hb : P.Slow t (fun y => |d.b (t,x,y)| + d.eta (t,x,y)^2) := by
    refine Potential.Slow.of_power ht ((d.mb.comp hm).norm.add ((d.meta'.comp hm).pow_const 2))
      B.one_lt.le (K := 2*B.C) ?_
    filter_upwards [d.ae_factor] with y hy
    change |‖d.b (t,x,y)‖ + d.eta (t,x,y)^2|^B.h ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (B.growth t ht x y hy y hy).trans_eq (by ring)
  have he : P.Slow t (fun y => d.eta (t,x,y)^2) := by
    refine hb.mono ((d.meta'.comp hm).pow_const 2) (ae_of_all _ fun y => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)
  obtain ⟨K,_,hk⟩ := B.variance_growth
  have hv : P.Slow t (fun y => d.V (t,x,y)) :=
    Potential.Slow.of_power ht (d.mV.comp hm) B.one_lt.le (K := K)
      (d.ae_factor.mono fun y hy => hk (t,x,y) ⟨ht,hy⟩)
  exact ⟨hb.mono (d.mb.comp hm) (ae_of_all _ fun _ =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _)),he,
    Potential.Slow.of_sq ht (d.meta'.comp hm) he (ae_of_all _ fun _ => le_rfl),
    Potential.Slow.of_sq ht (d.mV.comp hm).sqrt hv (d.ae_factor.mono fun y hy =>
      (Real.sq_sqrt (d.V_pos t ht x y hy).le).le),
    Potential.Slow.bounded P ht (d.mrho.comp hm) (C := d.rhoStar)
      (d.ae_factor.mono fun y hy => d.correlation _ ht x y hy)⟩


theorem Good.growth {B : Bounds P D} (h : B.Good t x) (ht : t ∈ Icc 0 d.T) :
    P.Slow t (fun y => D.drift (t,x,y)) ∧ P.Slow t (fun y => D.mixed (t,x,y)) ∧
    P.Slow t (fun y => D.l (t,x,y)) ∧ P.Slow t (fun y => D.aY (t,x,y)) ∧
    P.Slow t (fun y => D.kY (t,x,y)) := by
  have hm : Measurable (fun y : ℝ => (t,x,y)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  obtain ⟨hb,_,he,hv,_⟩ := B.basic_growth ht x
  have hu := (Potential.Slow.R P ht).const_mul ht (2*B.C)
  have hd : P.Slow t (fun y => D.drift (t,x,y)) := by
    refine Potential.Slow.of_sq ht
      (((d.mb.comp hm).sub ((D.maY.comp hm).div_const 2)).div (d.meta'.comp hm)) hu ?_
    filter_upwards [h.2.2] with y hy
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hy)
  have hk : P.Slow t (fun y => D.mixed (t,x,y)) := by
    refine Potential.Slow.of_sq ht ((D.mkY.comp hm).div (d.mV.comp hm).sqrt) hu ?_
    filter_upwards [h.2.2] with y hy
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hy)
  refine ⟨hd,hk,Potential.Slow.of_sq ht (D.ml.comp hm) hu ?_,?_,?_⟩
  · exact h.2.2.mono fun _ hy => (le_add_of_nonneg_left
      (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hy
  · refine ((hb.sub (he.mul hd)).const_mul ht 2).mono (D.maY.comp hm) ?_
    filter_upwards [d.ae_factor] with y hy
    change |D.aY (t,x,y)| ≤ |2*(d.b (t,x,y) - d.eta (t,x,y) *
      ((d.b (t,x,y) - D.aY (t,x,y)/2) / d.eta (t,x,y)))|
    rw [mul_div_cancel₀ _ (d.eta_pos _ ht _ _ hy).ne']
    exact (congrArg abs (by ring)).le
  · refine (hv.mul hk).mono (D.mkY.comp hm) ?_
    filter_upwards [d.ae_factor] with y hy
    change |D.kY (t,x,y)| ≤ |sqrt (d.V (t,x,y)) * (D.kY (t,x,y) / sqrt (d.V (t,x,y)))|
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (d.V_pos _ ht _ _ hy)).ne']

end Bounds
end
end LSV.Interval
