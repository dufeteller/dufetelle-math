/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingSeries

/-!
# Polynomial factors on the two dyadic indices
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}


def depth (z : ℕ × ℕ) := z.1+z.2+1

/-- Summability with every strictly positive power of the finer radius. -/
def Mild (f : ℕ × ℕ → ℝ) :=
  ∀ r : ℝ, 0 < r → Summable (fun z => f z*radius (depth z)^r)

namespace Mild

variable {f g : ℕ × ℕ → ℝ}

theorem atom (h : 0 < r) :
    Summable (fun n : ℕ => radius n^r) ∧ Summable (fun n : ℕ => (n:ℝ)*radius n^r) := by
  let a := (1/2:ℝ)^r
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := rpow_lt_one (by norm_num) (by norm_num) h
  have he (n : ℕ) : radius n^r = a^n := by
    unfold radius a
    rw [← rpow_natCast_mul (by norm_num),mul_comm (n:ℝ) r,rpow_mul_natCast (by norm_num)]
  simp only [he]
  refine ⟨summable_geometric_of_lt_one ha.le hb,?_⟩
  simpa using summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖a‖ < 1 by rw [Real.norm_of_nonneg ha.le]; exact hb)

theorem product {u v : ℕ → ℝ}
    (hu : Summable (fun n => u n*radius n^r))
    (hv : Summable (fun n => v n*radius n^r)) :
    Summable (fun z : ℕ × ℕ => u z.1*v z.2*radius (depth z)^r) := by
  refine (((hu.norm.mul_norm hv.norm).of_norm).mul_right (radius 1^r)).congr ?_
  intro z
  rw [depth,multiply,multiply,mul_rpow (mul_pos (radius_pos _) (radius_pos _)).le
    (radius_pos _).le,mul_rpow (radius_pos _).le (radius_pos _).le]
  ring

theorem const (a : ℝ) : Mild (fun _ => a) := by
  intro r hr
  have h : Summable (fun n => (1:ℝ)*radius n^r) := by simpa using (atom hr).1
  simpa using (product (r := r) (u := fun _ => 1) (v := fun _ => 1) h h).mul_left a

theorem fst : Mild (fun z => (z.1:ℝ)) := by
  intro r hr
  simpa using product (r := r) (u := Nat.cast) (v := fun _ => 1) (atom hr).2
    (by simpa using (atom hr).1)

theorem snd : Mild (fun z => (z.2:ℝ)) := by
  intro r hr
  simpa using product (r := r) (u := fun _ => 1) (v := Nat.cast)
    (by simpa using (atom hr).1) (atom hr).2

theorem add (h : Mild f) (k : Mild g) : Mild (fun z => f z+g z) := by
  intro r hr
  simpa only [add_mul] using (h r hr).add (k r hr)

theorem mul (h : Mild f) (k : Mild g) : Mild (fun z => f z*g z) := by
  intro r hr
  have ha := h _ (half_pos hr)
  have hb := k _ (half_pos hr)
  have hc : ∀ z, ‖f z*radius (depth z)^(r/2)‖ ≤ ∑' w, ‖f w*radius (depth w)^(r/2)‖ :=
    fun z => ha.norm.le_tsum z (fun _ _ => norm_nonneg _)
  apply (hb.norm.mul_left (∑' w, ‖f w*radius (depth w)^(r/2)‖)).of_norm_bounded
  intro z
  have he : f z * g z * radius (depth z)^r =
      (f z*radius (depth z)^(r/2))*(g z*radius (depth z)^(r/2)) := by
    rw [mul_mul_mul_comm (f z),← rpow_add (radius_pos _),add_halves]
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _)

theorem index : Mild (fun z => (depth z:ℝ)) := by
  simpa only [depth,Nat.cast_add,Nat.cast_one] using (fst.add snd).add (const 1)

end Mild


end Truncated
end
end LSV.Calibration.CIR
