/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HolderFlux

/-!
# Cost of the amplitude derivative on a shrinking time interval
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

variable {ν K B m : ℝ}
namespace Frequency
variable (F : Frequency)


def debit (K : ℝ) := F.loss K + 3^F.m*(F.b*2)*(K+1)

theorem debit_nonneg (hk : 0 ≤ K) : 0 ≤ F.debit K :=
  add_nonneg (F.loss_nonneg hk) (by positivity)

theorem clock_floor (hr : Fine r) (ht : t ∈ slab r) :
    r^F.b ≤ clock t^F.b ∧ clock t^F.b ≤ 1 := by
  obtain ⟨h,hp,_,hu⟩ := slab_clock hr ht
  exact ⟨pow_le_pow_left₀ hr.1.le (by rw [clock_eq h]; linarith [ht.1]) _,
    pow_le_one₀ hp.le (by linarith)⟩

theorem modulated_lower (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K)
    (hr : Fine r) (ht : t ∈ slab r) (hx : |x| ≤ 1) :
    r^F.b/(3^F.m*F.width r) * window r t * (cut x * cos (F.phase t x)^2) - F.debit K ≤
      F.modulated (t,x)*grad (F.probe r) (t,x) := by
  let e := F.b*F.speed t*(F.length t*cos (F.phase t x)-sin (F.phase t x))
  have hh : t ≤ 1 := by linarith [(slab_time hr ht).2]
  have hl := F.length_pos (slab_clock hr ht).1
  have hd := (F.width_small hr).1
  have hs : F.speed t ≤ 1 := pow_le_one₀ (clock_nonneg _) (clock_le hh)
  have hp : 0 ≤ F.speed t := pow_nonneg (clock_nonneg _) _
  have he : |e| ≤ F.b*2 := by
    have hu : |F.length t*cos (F.phase t x)| ≤ 1 := by
      rw [abs_mul,abs_of_pos hl]
      exact (mul_le_of_le_one_left (abs_nonneg _) (F.length_le hh)).trans (abs_cos_le_one _)
    unfold e
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ F.b*F.speed t)]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hs) ((abs_sub _ _).trans
      (by linarith [abs_sin_le_one (F.phase t x)])) (abs_nonneg _) (by positivity)
  have hf : |F.length t * e * grad (F.probe r) (t,x)| ≤ 3^F.m * (F.b*2) * (K+1) := by
    rw [abs_mul,abs_mul,abs_of_pos hl]
    calc
      _ ≤ 3^F.m*F.width r*(F.b*2)*((K+1)/F.width r) := by
        gcongr
        · exact (F.comparable hr ht).2
        · exact F.grad_bound hk hK hr t x
      _ = _ := by field_simp
  have h₀ := F.osc_lower hk hK hr ht hx
  have h₁ := F.clock_floor hr ht
  have hrp := hr.1
  have h₂ := pow_nonneg (clock_nonneg t) F.b
  let L := 1/(3^F.m*F.width r) * window r t * (cut x * cos (F.phase t x)^2)
  have h₃ : 0 ≤ L := by
    have hw : 0 ≤ window r t := (cut_range _).1
    have := (cut_range x).1
    unfold L
    positivity
  have h₄ : L - F.debit K ≤
      (F.oscillation (t,x)+F.length t*e)*grad (F.probe r) (t,x) := by
    unfold L debit
    linarith only [h₀,(abs_le.mp hf).1]
  rw [modulated,mul_assoc (clock (t,x).1^F.b)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ h₂)
  rw [mul_sub,show r^F.b/(3^F.m*F.width r) * window r t * (cut x * cos (F.phase t x)^2)
    = r^F.b*L by unfold L; ring]
  exact sub_le_sub (mul_le_mul_of_nonneg_right h₁.1 h₃)
    (mul_le_of_le_one_left (F.debit_nonneg hk) h₁.2)

end Frequency
end Wave
end
end LSV.Calibration.CIR
