/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingRatio

/-!
# Squared derivative of the localized price pulse
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


open scoped Classical

def speed (t x : ℝ) :=
  deriv cut (x/(2*width t)) * span t * (2+sine t x) + mask t x * cos (x / span t^3)
def change (t x : ℝ) :=
  if t ∈ active then mask t x * speed t x / (64*span t^3) else 0
def level (K : ℝ) := (3*K+1)^2
def expense (K t : ℝ) := level K / (width t)^3

theorem change_meas : Measurable (fun z : Pt => change z.1 z.2) := by
  have hh := span_meas
  have hw := width_meas
  have hc := Wave.cut_smooth.continuous.measurable
  have hd := (contDiff_infty_iff_deriv.mp Wave.cut_smooth).2.continuous.measurable
  unfold change mask speed sine
  exact Measurable.ite (measurable_fst measurableSet_Ioo) (by unfold mask; fun_prop) measurable_const

theorem weight_deriv (t x : ℝ) : HasDerivAt (weight t) (change t x) x := by
  by_cases ht : t ∈ active
  · have hm : HasDerivAt (mask t) (deriv cut (x/(2*width t))*(1/(2*width t))) x :=
      (Wave.cut_smooth.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id' x).div_const _)
    have hs : HasDerivAt (sine t) (cos (x/span t^3)*(1/span t^3)) x :=
      ((hasDerivAt_id' x).div_const _).sin
    have hh := ((((hm.pow 2).mul (hs.const_add 2)).sub_const (average t)).div_const 64)
    unfold weight
    simp only [pulse,change,ht,ite_true]
    convert hh using 1
    have hp := (span_fine t).1
    simp only [speed,width,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    field_simp
  unfold weight
  simpa only [pulse,change,ht,ite_false] using
    (hasDerivAt_const x ((0-average t)/64))

theorem change_zero (hx : x ∉ band t) : change t x = 0 := by
  have he : weight t =ᶠ[𝓝 x] fun _ => (0-average t)/64 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show x ∈ (band t)ᶜ from hx)] with y hy
    rw [weight,pulse_zero (show y ∉ band t from hy)]
  exact (weight_deriv t x).deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))

theorem level_nonneg (K : ℝ) : 0 ≤ level K := sq_nonneg _
theorem expense_nonneg (K t : ℝ) : 0 ≤ expense K t :=
  div_nonneg (level_nonneg _) (pow_nonneg (width_small t).1.le _)

theorem speed_bound (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (t x : ℝ) :
    |speed t x| ≤ 3*K+1 := by
  have hm : mask t x ∈ Icc (0:ℝ) 1 := cut_range _
  have hs : |2+sine t x| ≤ 3 := (abs_add_le _ _).trans (by
    linarith [show |sine t x| ≤ 1 from abs_sin_le_one _,show |(2:ℝ)|=2 by norm_num])
  have ht := span_fine t
  rw [speed]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul (mask _ _),abs_of_pos ht.1,abs_of_nonneg hm.1]
  calc
    _ ≤ K*1*3+1*1 := by
      have := ht.1
      have := hm.1
      gcongr
      · exact hK _
      · linarith [ht.2]
      · exact hm.2
      · exact abs_cos_le_one _
    _ = _ := by ring

theorem change_bound (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (t x : ℝ) :
    change t x^2 ≤ expense K t * pulse t x := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (speed_bound hk hK t x) 2
  rw [sq_abs] at hs
  have ht := (span_fine t).1
  by_cases hh : t ∈ active
  · rw [change,ite_eq_left hh,expense,level,width,pulse,ite_eq_left hh]
    have he : 1 ≤ 2+sine t x := by unfold sine; linarith [neg_one_le_sin (x/span t^3)]
    have hu := le_mul_of_one_le_right (sq_nonneg (3*K+1)) he
    have hp := mul_le_mul_of_nonneg_left (hs.trans hu) (sq_nonneg (mask t x))
    field_simp
    nlinarith only [hp,mul_nonneg (sq_nonneg (mask t x)) (sq_nonneg (speed t x))]
  simp [change,pulse,hh]

end Coupling

end
end LSV.Calibration.CIR
