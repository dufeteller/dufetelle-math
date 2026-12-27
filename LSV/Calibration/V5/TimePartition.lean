/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Band

/-!
# Temporal derivative of the finite partition at positive dates
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Band
variable (W : Band P ι)

def tiltRate (w : Parameter ι) (y : ℝ) :=
  (-W.A.L * P.Ut (W.time w.1,y) - 2*W.time w.1 * W.E w y) / (W.time w.1)^2

def partitionRate (w : Parameter ι) :=
  ∫ y, exp (W.E w y) * W.tiltRate w y ∂(volume.restrict d.I)

theorem tiltRate_measurable (w : Parameter ι) : Measurable (W.tiltRate w) :=
  ((measurable_const.mul (P.mt.comp (measurable_const.prodMk measurable_id))).sub
    (measurable_const.mul (W.E_measurable w))).div_const _

theorem tiltRate_continuous {y : ℝ} (hy : y ∈ d.I) :
    Continuous (fun w : Parameter ι => W.tiltRate w y) := by
  have ht := W.time_continuous.comp (continuous_fst (Y := (ι → ℝ) × ℝ))
  have hu : Continuous (fun w : Parameter ι => P.Ut (W.time w.1,y)) :=
    (P.continuous P.Ut (by simp)).comp_continuous
      (ht.prodMk continuous_const) (fun w => ⟨W.time_domain w.1,hy⟩)
  exact ((continuous_const.mul hu).sub
    ((continuous_const.mul ht).mul (W.E_continuous hy))).div
    (ht.pow 2) (fun w => pow_ne_zero _ (W.time_pos _).ne')


theorem tiltRate_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M → ∀ y ∈ d.I,
      ‖W.tiltRate w y‖ ≤ C * W.growth w.1 y := by
  let K := (W.radius M + W.A.L) / W.τ^2
  have hL := W.A.positive
  have hτ := W.hτ.1
  have hT := d.T_pos
  have hb : 0 ≤ W.radius M := by unfold radius; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨(W.A.L + 2*d.T*K) / W.τ^2,by positivity,?_⟩
  intro w hw y hy
  have hg := W.growth_lower w.1 hy
  have hg' := zero_le_one.trans hg
  have hu := P.lower _ (W.time_domain w.1) y hy
  have hr := P.upper _ (W.time_domain w.1) y hy
  have hU : |P.U (W.time w.1,y)| ≤ W.growth w.1 y := by
    rw [abs_of_nonneg (zero_le_one.trans hu)]
    exact hr.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hUt : |P.Ut (W.time w.1,y)| ≤ W.growth w.1 y :=
    le_add_of_nonneg_left (zero_le_one.trans (hu.trans hr))
  have ht := pow_le_pow_left₀ hτ.le (W.time_mem w.1).1 2
  have ht' := W.time_pos w.1
  have he : |W.E w y| ≤ K * W.growth w.1 y := by
    change |((∑ i, w.2.1 i * W.A.test i (w.2.2,y)) - W.A.L * P.U (W.time w.1,y)) /
      (W.time w.1)^2| ≤ _
    unfold K
    rw [abs_div,abs_of_pos (pow_pos ht' 2),div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ht
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hL,add_mul]
    exact add_le_add ((W.numerator_bound w hw y).trans (le_mul_of_one_le_right hb hg))
      (mul_le_mul_of_nonneg_left hU hL.le)
  unfold tiltRate
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos ht' 2),div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ht
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos hL,abs_mul,abs_of_pos (by positivity : 0 < 2 * W.time w.1),
    add_mul,mul_assoc (2*d.T)]
  exact add_le_add (mul_le_mul_of_nonneg_left hUt hL.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left (W.time_mem w.1).2 (by norm_num)) he
      (abs_nonneg _) (by positivity))

theorem partitionRate_continuous : Continuous W.partitionRate :=
  W.continuous_integral W.tiltRate W.tiltRate_measurable
    (fun _ hy => W.tiltRate_continuous hy) W.tiltRate_bound

theorem tilt_derivative (v : ι → ℝ) (x : ℝ) {y : ℝ} (hy : y ∈ d.I)
    {s : ℝ} (hs : s ∈ Ioo W.τ d.T) :
    HasDerivAt (fun r => W.E (r,v,x) y) (W.tiltRate (s,v,x) y) s := by
  let a := ∑ i, v i * W.A.test i (x,y)
  have hp := W.hτ.1.trans hs.1
  have hw : s ∈ Icc W.τ d.T := ⟨hs.1.le,hs.2.le⟩
  have hU := (P.dt s ⟨hp.le,hs.2.le⟩ y hy).hasDerivAt (Icc_mem_nhds hp hs.2)
  have hd : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by
    simpa using! (hasDerivAt_id' s).pow 2
  have he (r : ℝ) (hr : r ∈ Icc W.τ d.T) : W.E (r,v,x) y =
      (a - W.A.L * P.U (r,y)) / r^2 := by
    change (a - W.A.L * P.U (W.time r,y)) / (W.time r)^2 = _
    rw [W.time_eq hr]
  have h := ((hasDerivAt_const s a).sub (hU.const_mul W.A.L)).fun_div hd (pow_pos hp 2).ne'
  apply HasDerivAt.congr_of_eventuallyEq _ (show (fun r => W.E (r,v,x) y) =ᶠ[𝓝 s]
    (fun r => (a - W.A.L * P.U (r,y)) / r^2) from
    by filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr; exact he r hr)
  convert h using 1
  unfold tiltRate
  rw [he s hw]
  simp only [W.time_eq hw,Pi.sub_apply]
  field_simp
  ring

theorem partition_derivative (v : ι → ℝ) (x : ℝ) {s : ℝ} (hs : s ∈ Ioo W.τ d.T) :
    HasDerivAt (fun r => W.Z (r,v,x)) (W.partitionRate (s,v,x)) s := by
  obtain ⟨G,hi,hg⟩ := W.uniform_majorant ‖v‖
  obtain ⟨C,hC,h⟩ := W.tiltRate_bound ‖v‖ (norm_nonneg _)
  let F := fun r y => exp (W.E (r,v,x) y)
  let D := fun r y => F r y * W.tiltRate (r,v,x) y
  have hm (r : ℝ) : Measurable (F r) := (W.E_measurable (r,v,x)).exp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Ioo_mem_nhds hs.1 hs.2) (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    ((W.family s).integrable_exp v x)
    ((hm s).mul (W.tiltRate_measurable _)).aestronglyMeasurable ?_ (hi.const_mul C) ?_).2
  · filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
    intro r _
    unfold D F
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (h (r,v,x) le_rfl _ hy) (exp_pos _).le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg (r,v,x) le_rfl _ hy) hC
  · filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
    exact fun r hr => (W.tilt_derivative v x hy hr).exp

end Band
end
end LSV.Calibration.V5
