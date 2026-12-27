/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SectionCalculus

/-!
# Subexponential growth relative to the potential

Finite products of coefficients, score fields and derivatives on the
factor interval are treated by a single closure argument. All bounds
here are on one factor section. They imply integrability at a fixed
rank and the decay needed for integration by parts.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {t : ℝ} {f g : ℝ → ℝ}

structure Potential.Slow (P : Potential d) (t : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ᵐ y ∂d.factor, |f y| ≤ K * exp (ε * P.U (t,y))

namespace Potential.Slow

theorem mono (hf : P.Slow t f) (hg : Measurable g)
    (h : ∀ᵐ y ∂d.factor, |g y| ≤ |f y|) : P.Slow t g := by
  refine ⟨hg,fun ε he => ?_⟩
  obtain ⟨K,hK,hb⟩ := hf.bound ε he
  exact ⟨K,hK,(h.and hb).mono fun _ hy => hy.1.trans hy.2⟩

theorem add (hf : P.Slow t f) (hg : P.Slow t g) :
    P.Slow t (fun y => f y + g y) := by
  refine ⟨hf.measurable.add hg.measurable,fun ε he => ?_⟩
  obtain ⟨K,hK,hb⟩ := hf.bound ε he
  obtain ⟨M,hM,hm⟩ := hg.bound ε he
  refine ⟨K+M,by positivity,?_⟩
  filter_upwards [hb,hm] with y hy hy'
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hy hy')

theorem sub (hf : P.Slow t f) (hg : P.Slow t g) :
    P.Slow t (fun y => f y - g y) := by
  have hn := hg.mono hg.measurable.neg (ae_of_all _ fun _ => (abs_neg _).le)
  simpa only [sub_eq_add_neg,Pi.neg_apply] using hf.add hn

theorem mul (hf : P.Slow t f) (hg : P.Slow t g) :
    P.Slow t (fun y => f y * g y) := by
  refine ⟨hf.measurable.mul hg.measurable,fun ε he => ?_⟩
  obtain ⟨K,hK,hb⟩ := hf.bound _ (half_pos he)
  obtain ⟨M,hM,hm⟩ := hg.bound _ (half_pos he)
  refine ⟨K*M,by positivity,?_⟩
  filter_upwards [hb,hm] with y hy hy'
  rw [abs_mul]
  refine (mul_le_mul hy hy' (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add,← add_mul,add_halves]

theorem sq (hf : P.Slow t f) : P.Slow t (fun y => f y ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem bounded (P : Potential d) (ht : t ∈ Icc 0 d.T) (hm : Measurable f)
    {C : ℝ} (hb : ∀ᵐ y ∂d.factor, |f y| ≤ C) : P.Slow t f := by
  refine ⟨hm,fun ε he => ⟨|C|+1,by positivity,?_⟩⟩
  filter_upwards [hb,d.ae_factor] with y hy hy'
  refine (hy.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))).trans ?_
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg he.le (P.pos ht hy').le))

theorem const (P : Potential d) (ht : t ∈ Icc 0 d.T) (c : ℝ) :
    P.Slow t (fun _ => c) :=
  bounded P ht measurable_const (C := |c|) (ae_of_all _ fun _ => le_rfl)

theorem const_mul (hf : P.Slow t f) (ht : t ∈ Icc 0 d.T) (c : ℝ) :
    P.Slow t (fun y => c * f y) := (const P ht c).mul hf

theorem envelope (P : Potential d) (ht : t ∈ Icc 0 d.T)
    (hm : Measurable f)
    (hb : ∀ y ∈ d.I, |f y| ≤ P.R (t,y) + |P.Ut (t,y)| + |P.Uy (t,y)| + |P.Uyy (t,y)|) :
    P.Slow t f := by
  refine ⟨hm,fun ε he => ?_⟩
  obtain ⟨K,hK,h⟩ := P.envelope ε he
  exact ⟨K,hK,d.ae_factor.mono fun y hy => (hb y hy).trans (h t ht y hy)⟩

theorem R (P : Potential d) (ht : t ∈ Icc 0 d.T) :
    P.Slow t (fun y => P.R (t,y)) := by
  apply envelope P ht (P.mR.comp (measurable_const.prodMk measurable_id))
  intro y hy
  simp only [Function.comp_apply,id_eq]
  rw [abs_of_pos (P.R_pos ht hy)]
  linarith [abs_nonneg (P.Ut (t,y)),abs_nonneg (P.Uy (t,y)),abs_nonneg (P.Uyy (t,y))]

theorem Uy (P : Potential d) (ht : t ∈ Icc 0 d.T) :
    P.Slow t (fun y => P.Uy (t,y)) := by
  apply envelope P ht (P.my.comp (measurable_const.prodMk measurable_id))
  intro y hy
  simp only [Function.comp_apply,id_eq]
  linarith [P.R_pos ht hy,abs_nonneg (P.Ut (t,y)),abs_nonneg (P.Uyy (t,y))]

theorem Uyy (P : Potential d) (ht : t ∈ Icc 0 d.T) :
    P.Slow t (fun y => P.Uyy (t,y)) := by
  apply envelope P ht (P.myy.comp (measurable_const.prodMk measurable_id))
  intro y hy
  simp only [Function.comp_apply,id_eq]
  linarith [P.R_pos ht hy,abs_nonneg (P.Ut (t,y)),abs_nonneg (P.Uy (t,y))]

end Potential.Slow
end
end LSV.Interval
