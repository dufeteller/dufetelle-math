/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorAverage

/-!
# Quadratic inequalities and mass bounds preserved by averaging
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {n : ℕ} {a s X Y : ℝ}

open ProbabilityTheory
variable {m : Point → ℝ} {F G : Point → Cell → ℝ} {Q : Kernel ℝ Cell} [IsMarkovKernel Q]


variable {H : Point → Cell → ℝ} {z : Cell}
omit [IsMarkovKernel Q]

theorem square_aux {d a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : d^2 ≤ a*b) :
    2*p*q*d ≤ p^2*a + q^2*b := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he,zero_mul] at h
    have hz : d = 0 := by nlinarith
    simpa [hz,← he] using (mul_nonneg (sq_nonneg q) hb)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [sq_nonneg (p*a-q*d),mul_le_mul_of_nonneg_left h (sq_nonneg q)]

theorem square_avg (hf : Dom m F) (hg : Dom m G) (hh : Dom m H) (hi : sliceInt Q m t)
    (h : ∀ᵐ b ∂Q t, 0 ≤ F (t,b) z ∧ 0 ≤ K*G (t,b) z ∧
      H (t,b) z^2 ≤ F (t,b) z * (K*G (t,b) z)) :
    avg Q H (t,z)^2 ≤ avg Q F (t,z) * (K*avg Q G (t,z)) := by
  let p := avg Q H (t,z)
  let q := avg Q F (t,z)
  have hn : 0 ≤ q := integral_nonneg_of_ae (h.mono fun _ hb => hb.1)
  rcases hn.eq_or_lt with hz | hp
  · have he := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ hb => hb.1)
      (hf.int hi z)).mp hz.symm
    have he' : avg Q H (t,z) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [h,he] with b hb he
      change F (t,b) z = 0 at he
      have hh' := hb.2.2
      rw [he,zero_mul] at hh'
      exact eq_zero_of_pow_eq_zero (le_antisymm hh' (sq_nonneg _))
    rw [he',show avg Q F (t,z) = 0 from hz.symm]
    simp
  have he := integral_mono_ae ((hh.int hi z).const_mul (2*p*q))
    (((hf.int hi z).const_mul (p^2)).add (((hg.int hi z).const_mul K).const_mul (q^2)))
    (h.mono fun _ hb => square_aux hb.1 hb.2.1 hb.2.2)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add ((hf.int hi z).const_mul _)
    (((hg.int hi z).const_mul K).const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at he
  change 2*p*q*p ≤ p^2*q + q^2*(K*avg Q G (t,z)) at he
  apply le_of_mul_le_mul_left _ hp
  change q*p^2 ≤ q*(q*_)
  linarith only [he]

theorem avg_nonneg (h : ∀ᵐ b ∂Q t, 0 ≤ F (t,b) z) :
    0 ≤ avg Q F (t,z) := integral_nonneg_of_ae h

end InteriorDensity


end
end LSV.Calibration.CIR
