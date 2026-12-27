/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingMass

/-!
# Detecting the spatial oscillation of the comparison coefficient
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

variable (hd : small d) (hu : t ∈ dates d)


def coefficient (ν : ℝ) (z : Pt) := exp z.2 / √(M ν z.1 z.2)
def contrast (ν : ℝ) := ν/2048
def drift (ν : ℝ) := 2/√(ν/2)

theorem M_meas (ν : ℝ) : Measurable (fun z : Pt => M ν z.1 z.2) :=
  measurable_const.mul ((measurable_const.sub weight_meas).add
    (weight_meas.mul (width_meas.comp measurable_fst)))

theorem coefficient_meas (ν : ℝ) : Measurable (coefficient ν) :=
  measurable_snd.exp.div (M_meas ν).sqrt

theorem M_cont (ν t : ℝ) : Continuous (M ν t) := by
  have hh := pulse_cont t
  unfold M norm weight
  fun_prop

theorem time_mem (ha : t ∈ active) : t ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [ha.1],ha.2.le⟩

theorem seg_in (hd : small d) : segment d ⊆ Wave.prices := by
  have : d^2 ≤ 1 := pow_le_one₀ hd.1.le (by linarith [hd.2])
  exact Icc_subset_Icc (neg_le_neg this) this

theorem M_change (ht' : t ∈ active) (hx : x ∈ core t) (ν : ℝ) :
    M ν t 0 - M ν t x = (ν*(1-width t)/64)*sine t x := by
  have h₀ : (0:ℝ) ∈ core t := ⟨neg_nonpos.mpr (width_small t).1.le,(width_small t).1.le⟩
  simp only [M,norm,weight,pulse_core ht' hx,pulse_core ht' h₀,sine,zero_div,sin_zero]
  ring

include hν

theorem contrast_pos : 0 < contrast ν := div_pos hν.1 (by norm_num)
theorem drift_pos : 0 < drift ν := by have := hν.1; unfold drift; positivity

theorem M_pos (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < M ν t x :=
  lt_of_lt_of_le (half_pos hν.1) (M_range hν ht x).1

theorem inverse_lower (ht' : t ∈ active) (hx : x ∈ core t) :
    contrast ν * sine t x ^ 2 ≤ ((√(M ν t x))⁻¹-(√(M ν t 0))⁻¹)*sine t x := by
  have ht₀ := time_mem ht'
  let a := √(M ν t x)
  let b := √(M ν t 0)
  have ha : 0 < a := sqrt_pos.mpr (M_pos hν ht₀ _)
  have hb : 0 < b := sqrt_pos.mpr (M_pos hν ht₀ _)
  have hx' : a^2 = M ν t x := sq_sqrt (M_pos hν ht₀ _).le
  have hz : b^2 = M ν t 0 := sq_sqrt (M_pos hν ht₀ _).le
  have ha' : a ≤ 2 := by nlinarith [(M_range hν ht₀ x).2,hν.2]
  have hb' : b ≤ 2 := by nlinarith [(M_range hν ht₀ 0).2,hν.2]
  have he : a*b*(a+b) ≤ 16 := by
    calc
      a*b*(a+b) ≤ (2:ℝ)*2*(2+2) := by gcongr
      _ = 16 := by norm_num
  have hf : contrast ν * (a*b*(a+b)) ≤ ν*(1-width t)/64 := by
    rw [contrast]
    nlinarith [hν.1,(width_small t).2]
  have hh := M_change ht' hx ν
  rw [← hx',← hz] at hh
  change _ ≤ (a⁻¹-b⁻¹)*_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < a*b*(a+b))
  have hg : (a⁻¹-b⁻¹)*sine t x*(a*b*(a+b)) = (b^2-a^2)*sine t x := by
    field_simp
    ring
  rw [hg,hh]
  nlinarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (sine t x))]

include hd hu

theorem signal_point (hx : x ∈ segment d) :
    contrast ν * sine t x ^ 2 - drift ν * d^2 ≤
      (coefficient ν (t,x)-(√(M ν t 0))⁻¹)*sine t x := by
  have ha := (active_dates hd hu).1
  have hp := M_pos hν (time_mem ha) x
  have he : |(exp x-1)/√(M ν t x)*sine t x| ≤ drift ν*d^2 := by
    rw [abs_mul,abs_div,abs_of_pos (sqrt_pos.mpr hp)]
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ |exp x-1|/√(M ν t x)) (show |sine t x| ≤ 1 from abs_sin_le_one _)).trans
    rw [drift,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) ((abs_exp_sub_one_le (abs_le.mpr (seg_in hd hx))).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by norm_num)))
      (sqrt_pos.mpr (half_pos hν.1)) (sqrt_le_sqrt (M_range hν (time_mem ha) x).1)
  have hh := inverse_lower hν ha (rect_core hd hu hx)
  simp only [coefficient,div_eq_mul_inv] at *
  linarith only [hh,(abs_le.mp he).1]

end Coupling

end
end LSV.Calibration.CIR
