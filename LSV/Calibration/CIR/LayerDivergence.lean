/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerTime

/-!
# One oscillating target and one family working for all time powers
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {ν K B : ℝ}

variable {m : ℝ}

namespace Frequency
variable (F : Frequency)


def Fast (ν : ℝ) := 2 ≤ (F.m:ℝ)*((1-ν)/2)

theorem fast_exists (hν : ν < 1) : ∃ F : Frequency, F.b = 0 ∧ F.Fast ν := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/(1-ν))
  have hh := (div_lt_iff₀ (by linarith : 0 < 1-ν)).mp hn
  refine ⟨⟨n+2,0,by omega⟩,rfl,?_⟩
  simp only [Fast,Nat.cast_add,Nat.cast_ofNat]
  linarith

def radius (n : ℕ) := 1/((n:ℝ)+16)

theorem radius_fine (n : ℕ) : Fine (radius n) := by
  unfold radius
  refine ⟨by positivity,?_⟩
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem size_amp (hr : Fine r) (ν : ℝ) :
    Layer.size ν (F.width r) * Layer.amp ν (F.width r) = F.width r / 8 := by
  have hd := (F.width_small hr).1
  have he := Layer.balance (F.width_small hr) ν
  field_simp at he
  unfold Layer.size
  linear_combination he / 8

theorem fast_bound (hf : F.Fast ν) (hr : Fine r) :
    F.width r ≤ 8*Layer.size ν (F.width r)*r^2 := by
  have hh : Layer.amp ν (F.width r) ≤ r^2 := by
    rw [Layer.amp,width,← rpow_natCast_mul hr.1.le,← rpow_natCast r 2]
    exact rpow_le_rpow_of_exponent_ge hr.1 (by linarith [hr.2]) (by simpa [Fast] using hf)
  have he := mul_le_mul_of_nonneg_left hh (Layer.size_pos (F.width_small hr) ν).le
  rw [F.size_amp hr] at he
  linarith

theorem divergence (ha : Admissible F.mass F.velocity 0 a) (hb : F.b = 0)
    (hν : ν ∈ Ioo (0:ℝ) 1) (hf : F.Fast ν) (hm : 0 ≤ m) :
    Tendsto (fun n => priceTerm (coefficient F.mass F.velocity a) (density F.mass a)
      (F.sectionLaw ν (radius n)) m) atTop atTop := by
  obtain ⟨K,hk,hK⟩ := cut_bound
  obtain ⟨B,hc,hB⟩ := background_bound
  let C := 4*a*F.loss K+2*B
  have hp := ha.positive
  have hg := F.gain_pos hp m
  have hl := F.loss_nonneg hk
  have hn : 0 ≤ C := by unfold C; positivity
  refine tendsto_atTop.2 fun L => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt ((L+C)*16/F.gain a m)
  filter_upwards [eventually_ge_atTop N] with n nh
  have hr := radius_fine n
  let r := radius n
  let e := Layer.size ν (F.width r)
  have hd : 0 < F.width r := (F.width_small hr).1
  have he : 0 < e := Layer.size_pos (F.width_small hr) _
  have hrp : 0 < r := hr.1
  have huv : e*r*C ≤ C :=
    mul_le_of_le_one_left hn ((mul_le_of_le_one_left hrp.le
      ((Layer.size_le hν (F.width_small hr)).trans (by norm_num))).trans (by linarith [show r ≤ 1/16 from hr.2]))
  have h₀ : (L+C)*16 ≤ F.gain a m/r := by
    have hh := (div_lt_iff₀ hg).mp hN
    unfold r radius
    rw [div_div_eq_mul_div,div_one]
    nlinarith [show (N:ℝ) ≤ n by exact_mod_cast nh]
  have h₁ : F.gain a m/r ≤ 8*e*(F.gain a m/F.width r*r) := by
    field_simp
    simpa only [e,r,mul_assoc,mul_left_comm,mul_comm] using F.fast_bound hf hr
  rw [F.term_eq ha hb hν hr m]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (F.time_lower hp hk hK hc hB hr hm)
    (by positivity : 0 ≤ e/2))
  change L ≤ e/2*(F.gain a m/F.width r*r-2*r*C)
  linarith only [h₀,h₁,huv]

end Frequency

end Wave
end
end LSV.Calibration.CIR
