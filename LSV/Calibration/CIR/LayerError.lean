/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerFlux

/-!
# Scale-independent error in the pairing with the price flux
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

namespace Frequency
variable (F : Frequency)


theorem osc_bound (hr : Fine r) (ht : t ∈ slab r) (hx : |x| ≤ 1) :
    |F.oscError (t,x)| ≤ 8*(F.m:ℝ) := by
  have hh := F.leading hr ht hx
  have hu : t ≤ 1 := by linarith [(slab_time hr ht).2]
  have hs : F.speed t ≤ 1 := pow_le_one₀ (clock_nonneg _) (clock_le hu)
  have hp : 0 ≤ F.speed t := pow_nonneg (clock_nonneg _) _
  have hm := Nat.cast_nonneg (α := ℝ) F.m
  have he : |F.lead t x - 2*(F.m:ℝ)*F.speed t| ≤ 5*(F.m:ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [hh.1,hh.2]
  have hf : |F.length t * (3*(F.m:ℝ)*F.speed t)| ≤ 3*(F.m:ℝ) := by
    have := F.length_nonneg t
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (F.length_le hu)).trans
      (mul_le_of_le_one_right (by positivity) hs)
  rw [oscError]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul _ (cos _)]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans he)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hf)).trans (by linarith)

def loss (K : ℝ) := 3*(F.m:ℝ)*K + 3^F.m * (8*(F.m:ℝ)) * (K+1)

theorem loss_nonneg (hk : 0 ≤ K) : 0 ≤ F.loss K := by unfold loss; positivity

theorem osc_lower (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K)
    (hr : Fine r) (ht : t ∈ slab r) (hx : |x| ≤ 1) :
    1/(3^F.m*F.width r) * window r t * (cut x * cos (F.phase t x)^2) - F.loss K ≤
      F.oscillation (t,x)*grad (F.probe r) (t,x) := by
  let c := cos (F.phase t x)
  let d := sin (F.phase t x)
  let g := grad (F.probe r) (t,x)
  have hh := F.leading hr ht hx
  have hd := (F.width_small hr).1
  have hl := F.length_pos (slab_clock hr ht).1
  have hw : window r t ∈ Icc (0:ℝ) 1 := cut_range _
  have he : |F.lead t x * c * (window r t * deriv cut x * d)| ≤ 3*(F.m:ℝ)*K := by
    rw [abs_mul,abs_mul,abs_mul _ d,abs_mul,abs_of_nonneg hw.1,
      abs_of_nonneg (zero_le_one.trans hh.1)]
    calc
      _ ≤ 3*(F.m:ℝ)*1*(1*K*1) := by
        have := hw.1
        gcongr
        · exact hh.2
        · exact abs_cos_le_one _
        · exact hw.2
        · exact hK _
        · exact abs_sin_le_one _
      _ = _ := by ring
  have hf : |F.length t * F.oscError (t,x)*g| ≤ 3^F.m * (8*(F.m:ℝ)) * (K+1) := by
    rw [abs_mul,abs_mul,abs_of_pos hl]
    calc
      _ ≤ 3^F.m*F.width r*(8*(F.m:ℝ))*((K+1)/F.width r) := by
        gcongr
        · exact (F.comparable hr ht).2
        · exact F.osc_bound hr ht hx
        · exact F.grad_bound hk hK hr t x
      _ = _ := by field_simp
  have hg : 1/(3^F.m*F.width r) * window r t * (cut x*c^2) ≤
      F.lead t x/F.length t * window r t * (cut x*c^2) := by
    have := (cut_range x).1
    have := hw.1
    gcongr
    · exact zero_le_one.trans hh.1
    · exact hh.1
    · exact (F.comparable hr ht).2
  have h₀ : F.oscillation (t,x)*g = F.lead t x/F.length t * window r t * (cut x*c^2) +
      F.lead t x * c * (window r t * deriv cut x * d) + F.length t * F.oscError (t,x)*g := by
    unfold g c d
    rw [oscillation,F.grad_eq hr.1]
    ring
  change _ ≤ F.oscillation (t,x)*g
  rw [h₀,loss]
  unfold c at *
  linarith only [hg,(abs_le.mp he).1,(abs_le.mp hf).1]

end Frequency

end Wave
end
end LSV.Calibration.CIR
