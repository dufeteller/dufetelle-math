/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Boundary
import LSV.Calibration.V5.Fibre

/-!
# Products under a single exponential envelope

The degree counts the number of factors paid for at rate α. The
density absorbs up to four of them, leaving the full integrable rate.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


/-- The bound may depend on the date, price and test parameters. -/
structure Grade (P : Potential d) (t : ℝ) (j : ℕ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ y ∂volume.restrict d.I,
    ‖f y‖ ≤ K * exp (j * P.alpha * P.U (t,y))

namespace Grade
variable {t : ℝ} {j k : ℕ} {f g : ℝ → ℝ}

theorem bounded (hm : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y, ‖f y‖ ≤ K) : Grade P t 0 f :=
  ⟨hm,K,hK,ae_of_all _ fun y => by simpa using h y⟩

theorem const (a : ℝ) : Grade P t 0 (fun _ => a) :=
  bounded measurable_const (norm_nonneg a) (fun _ => le_rfl)

theorem add (hf : Grade P t j f) (hg : Grade P t j g) : Grade P t j (fun y => f y + g y) := by
  obtain ⟨A,hA,h⟩ := hf.bound
  obtain ⟨B,hB,k⟩ := hg.bound
  refine ⟨hf.measurable.add hg.measurable,A+B,by positivity,?_⟩
  filter_upwards [h,k] with y hy hy'
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hy hy')

theorem sub (hf : Grade P t j f) (hg : Grade P t j g) : Grade P t j (fun y => f y - g y) := by
  obtain ⟨A,hA,h⟩ := hf.bound
  obtain ⟨B,hB,k⟩ := hg.bound
  refine ⟨hf.measurable.sub hg.measurable,A+B,by positivity,?_⟩
  filter_upwards [h,k] with y hy hy'
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hy hy')

theorem mul (hf : Grade P t j f) (hg : Grade P t k g) :
    Grade P t (j+k) (fun y => f y * g y) := by
  obtain ⟨A,hA,h⟩ := hf.bound
  obtain ⟨B,hB,k'⟩ := hg.bound
  refine ⟨hf.measurable.mul hg.measurable,A*B,by positivity,?_⟩
  filter_upwards [h,k'] with y hy hy'
  rw [norm_mul,Nat.cast_add,add_mul,add_mul,exp_add,mul_mul_mul_comm A]
  exact mul_le_mul hy hy' (norm_nonneg _) (by positivity)

theorem const_mul (hf : Grade P t j f) (a : ℝ) : Grade P t j (fun y => a*f y) := by
  simpa only [zero_add] using (const a).mul hf

theorem mul_const (hf : Grade P t j f) (a : ℝ) : Grade P t j (fun y => f y*a) :=
  hf.mul (const a)

theorem div_const (hf : Grade P t j f) (a : ℝ) : Grade P t j (fun y => f y/a) := by
  simpa only [div_eq_mul_inv] using hf.mul_const a⁻¹

theorem sq (hf : Grade P t j f) : Grade P t (j+j) (fun y => (f y)^2) := by
  simpa only [pow_two] using hf.mul hf

theorem mono (hf : Grade P t j f) (ht : t ∈ Icc 0 d.T) (hj : j ≤ k) : Grade P t k f := by
  obtain ⟨A,hA,h⟩ := hf.bound
  refine ⟨hf.measurable,A,hA,?_⟩
  filter_upwards [h,ae_restrict_mem d.isOpen.measurableSet] with y hy hi
  exact hy.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) P.alpha_pos.le)
    (zero_le_one.trans (P.lower _ ht _ hi)))) hA)

theorem of_envelope (ht : t ∈ Icc 0 d.T) (hm : Measurable f)
    (h : ∀ y ∈ d.I, ‖f y‖ ≤ 1 + P.R (t,y) + P.U (t,y) + |P.Ut (t,y)| +
      |P.Uy (t,y)| + |P.Uyy (t,y)|) : Grade P t 1 f := by
  obtain ⟨A,hA,k⟩ := P.envelope
  refine ⟨hm,A,hA.le,?_⟩
  filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
  simpa only [Nat.cast_one,one_mul] using (h y hy).trans (k t ht y hy)

theorem fields (P : Potential d) (ht : t ∈ Icc 0 d.T) :
    Grade P t 1 (fun y => P.R (t,y)) ∧ Grade P t 1 (fun y => P.U (t,y)) ∧
    Grade P t 1 (fun y => P.Ut (t,y)) ∧ Grade P t 1 (fun y => P.Uy (t,y)) ∧
    Grade P t 1 (fun y => P.Uyy (t,y)) := by
  refine ⟨of_envelope ht (P.mR.comp (measurable_const.prodMk measurable_id)) ?_,
    of_envelope ht (P.mU.comp (measurable_const.prodMk measurable_id)) ?_,
    of_envelope ht (P.mt.comp (measurable_const.prodMk measurable_id)) ?_,
    of_envelope ht (P.my.comp (measurable_const.prodMk measurable_id)) ?_,
    of_envelope ht (P.myy.comp (measurable_const.prodMk measurable_id)) ?_⟩
  all_goals
    intro y hy
    have hu := P.lower _ ht y hy
    have hr := P.upper _ ht y hy
    simp only [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hu),
      abs_of_nonneg (zero_le_one.trans (hu.trans hr))]
    linarith [abs_nonneg (P.Ut (t,y)),abs_nonneg (P.Uy (t,y)),abs_nonneg (P.Uyy (t,y))]

theorem growth {F : Point → ℝ} (hf : Growth P F) (ht : t ∈ Icc 0 d.T) (x : ℝ) :
    Grade P t 1 (fun y => F (t,x,y)) := by
  obtain ⟨A,hA,h⟩ := hf.bound
  obtain ⟨B,hB,k⟩ := (fields P ht).1.bound
  refine ⟨hf.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
    A*B,by positivity,?_⟩
  filter_upwards [k,ae_restrict_mem d.isOpen.measurableSet] with y hy hi
  rw [mul_assoc]
  exact (h (t,x,y) ⟨ht,hi⟩).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy) hA.le)

end Grade
end
end LSV.Calibration.V5
