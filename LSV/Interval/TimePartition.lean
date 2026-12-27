/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.WindowDomination
import LSV.Interval.ParameterDerivative

/-!
# Time derivative of the partition on a finite window

The time-clamped expressions are continuous on the whole line. Only
interior times are differentiated. The endpoints are treated later
using the fundamental theorem of calculus.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

namespace Window
variable (W : Window P ι)

def tiltRate (w : Parameter ι) (y : ℝ) :=
  (-W.L * P.Ut (W.time w.1,y) - 2*W.time w.1 * (W.atParam w).exponent y) / (W.time w.1)^2

def partitionRate (w : Parameter ι) :=
  ∫ y, exp ((W.atParam w).exponent y) * W.tiltRate w y ∂d.factor

theorem tiltRate_measurable (w : Parameter ι) : Measurable (W.tiltRate w) :=
  ((measurable_const.mul (P.mt.comp (measurable_const.prodMk measurable_id))).sub
    (measurable_const.mul (W.atParam w).measurable_exponent)).div_const _

theorem tiltRate_continuous {y : ℝ} (hy : y ∈ d.I) :
    Continuous (fun w : Parameter ι => W.tiltRate w y) := by
  have ht := W.time_continuous.comp (continuous_fst (Y := (ι → ℝ) × ℝ))
  have hu : Continuous (fun w : Parameter ι => P.Ut (W.time w.1,y)) :=
    (P.continuous P.Ut (by simp)).comp_continuous
      (ht.prodMk continuous_const) (fun w => ⟨(W.family w.1).ht,hy⟩)
  exact ((continuous_const.mul hu).sub
    ((continuous_const.mul ht).mul (W.atParam_continuous hy))).div
    (ht.pow 2) (fun w => pow_ne_zero _ (W.time_pos _).ne')

theorem tiltRate_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M → ∀ y ∈ d.I,
      ‖W.tiltRate w y‖ ≤ C * W.growth w.1 y := by
  let K := W.radius M + W.L / W.τ^2
  have hL := W.hL
  have hτ := W.hτ.1
  have hT := d.T_pos
  have hK : 0 ≤ K := add_nonneg (W.radius_nonneg hM) (by positivity)
  refine ⟨(W.L + 2*d.T*K) / W.τ^2,by positivity,?_⟩
  intro w hw y hy
  let f := W.atParam w
  have hg := W.growth_lower w.1 hy
  have hg' := zero_le_one.trans hg
  have hU : |P.U (W.time w.1,y)| ≤ W.growth w.1 y := by
    change |P.U (f.t,y)| ≤ _
    rw [abs_of_pos (P.pos f.ht hy)]
    exact (P.upper _ f.ht _ hy).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hUt : |P.Ut (W.time w.1,y)| ≤ W.growth w.1 y :=
    le_add_of_nonneg_left (P.R_pos f.ht hy).le
  have hz : |f.z y| ≤ W.radius M * W.growth w.1 y :=
    (((W.family w.1).z_bound hw w.2.2 y).trans (W.bound_le w.1 hM)).trans
      (le_mul_of_one_le_right (W.radius_nonneg hM) hg)
  have ht := pow_le_pow_left₀ hτ.le (W.time_mem w.1).1 2
  have ha : f.a ≤ W.L / W.τ^2 := div_le_div_of_nonneg_left hL.le (by positivity) ht
  have he : |f.exponent y| ≤ K * W.growth w.1 y := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos f.ha,show K = W.radius M + W.L / W.τ^2 from rfl,add_mul]
    exact add_le_add hz (mul_le_mul ha hU (abs_nonneg _) (by positivity))
  have ht' := W.time_pos w.1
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
    HasDerivAt (fun r => (W.atParam (r,v,x)).exponent y) (W.tiltRate (s,v,x) y) s := by
  let a := ∑ i, v i * W.test i (x,y)
  have hp := W.hτ.1.trans hs.1
  have hw : s ∈ Icc W.τ d.T := ⟨hs.1.le,hs.2.le⟩
  have hU := (P.dt s ⟨hp.le,hs.2.le⟩ y hy).hasDerivAt (Icc_mem_nhds hp hs.2)
  have hd : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by
    simpa using! (hasDerivAt_id' s).pow 2
  have he (r : ℝ) (hr : r ∈ Icc W.τ d.T) : (W.atParam (r,v,x)).exponent y =
      (a - W.L * P.U (r,y)) / r^2 := by
    change a / (W.time r)^2 - W.L / (W.time r)^2 * P.U (W.time r,y) = _
    rw [W.time_eq hr,div_mul_eq_mul_div,sub_div]
  have h := ((hasDerivAt_const s a).sub (hU.const_mul W.L)).fun_div hd (pow_pos hp 2).ne'
  apply HasDerivAt.congr_of_eventuallyEq _ (show (fun r => (W.atParam (r,v,x)).exponent y) =ᶠ[𝓝 s]
    (fun r => (a - W.L * P.U (r,y)) / r^2) from
    by filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr; exact he r hr)
  convert h using 1
  unfold tiltRate
  rw [he s hw]
  simp only [W.time_eq hw,Pi.sub_apply]
  field_simp
  ring

theorem partition_derivative (v : ι → ℝ) (x : ℝ) {s : ℝ} (hs : s ∈ Ioo W.τ d.T) :
    HasDerivAt (fun r => (W.atParam (r,v,x)).Z) (W.partitionRate (s,v,x)) s := by
  obtain ⟨G,hi,hg⟩ := W.uniform_majorant ‖v‖
  obtain ⟨C,hC,h⟩ := W.tiltRate_bound ‖v‖ (norm_nonneg _)
  let F := fun r y => exp ((W.atParam (r,v,x)).exponent y)
  let D := fun r y => F r y * W.tiltRate (r,v,x) y
  have hm (r : ℝ) : Measurable (F r) := (W.atParam (r,v,x)).measurable_exponent.exp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Ioo_mem_nhds hs.1 hs.2) (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    (W.atParam (s,v,x)).integrable_exp
    ((hm s).mul (W.tiltRate_measurable _)).aestronglyMeasurable ?_ (hi.const_mul C) ?_).2
  · filter_upwards [d.ae_factor] with y hy
    intro r _
    unfold D F
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (h (r,v,x) le_rfl _ hy) (exp_pos _).le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg (r,v,x) le_rfl _ hy) hC
  · filter_upwards [d.ae_factor] with y hy
    exact fun r hr => (W.tilt_derivative v x hy hr).exp

end Window
end
end LSV.Interval
