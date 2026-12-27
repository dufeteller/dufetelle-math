/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainPowers
import LSV.Calibration.CIR.DynamicBudget

/-!
# Three-factor estimate with a bounded factor of small square integral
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

open CIR.Dynamic (Budget)
open Gain (dual delta)
variable {F A N W E M K L B H v g : ℝ}


theorem bounded_gain (hp : 2 < p) (hA : 0 < A) (he : 0 < E)
    (hg : g ∈ Icc (0:ℝ) 2) (hs : g^2 ≤ A*E) :
    g ≤ 2*(A*E)^delta p := by
  rcases le_total (A*E) 1 with h|h
  · have hh := sqrt_le_sqrt hs
    rw [sqrt_sq hg.1,sqrt_eq_rpow] at hh
    have hu : delta p ≤ 1/2 := sub_le_self _ (one_div_pos.mpr (by linarith)).le
    exact (hh.trans (rpow_le_rpow_of_exponent_ge (mul_pos hA he) h hu)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact hg.2.trans (le_mul_of_one_le_right two_pos.le (one_le_rpow h (Gain.delta_pos hp).le))

theorem triple (hp : 2 < p) (hN : 0 < N) (hA : 0 < A) (hw : 0 < W) (he : 0 < E)
    (hg : g ∈ Icc (0:ℝ) 2) (hf : F/N ≤ E) (hs : g^2/A ≤ E)
    (hv : (|v|/W)^p ≤ E) :
    |v| *(√F*g) ≤ (2*W*√N*A^delta p)*E := by
  have ha := bounded_gain hp hA he hg ((div_le_iff₀' hA).mp hs)
  have hn := sqrt_le_sqrt ((div_le_iff₀' hN).mp hf)
  have ht := Gain.conjugate (v := |v|/W) hp he (by rwa [abs_of_nonneg (by positivity : 0 ≤ |v|/W)])
  rw [Real.sqrt_mul hN.le] at hn
  rw [mul_rpow hA.le he.le] at ha
  have h₀ : |v| *E^dual p ≤ W*E := by
    rwa [abs_of_nonneg (by positivity : 0 ≤ |v|/W),div_mul_eq_mul_div,div_le_iff₀' hw] at ht
  have hd : E^dual p = √E*E^delta p := by
    rw [sqrt_eq_rpow,← rpow_add he,dual,delta]
    congr 1
    ring
  rw [hd] at h₀
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hn ha hg.1 (by positivity))
    (abs_nonneg v)).trans ?_
  exact (le_of_eq (by ring : _ = 2*√N*A^delta p*(|v| *(√E*E^delta p)))).trans
    ((mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2*√N*A^delta p)).trans_eq (by ring))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {f u w : Ω → ℝ}

theorem triple_budget (hp : 2 < p) (hN : 0 < N) (hA : 0 < A) (hw : 0 < W)
    (h₁ : Budget μ (fun _ => 1) M)
    (hf : Budget μ f (K*N)) (hu : Budget μ (fun z => u z^2) (L*A))
    (hv : Budget μ (fun z => (|w z|/W)^p) B)
    (hg : ∀ᵐ z ∂μ, u z ∈ Icc (0:ℝ) 2 ∧ 0 ≤ f z)
    (hm : AEStronglyMeasurable (fun z => |w z| *(√(f z)*u z)) μ) :
    Budget μ (fun z => |w z| *(√(f z)*u z)) (2*W*√N*A^delta p*(M+K+L+B)) := by
  have hc := (((h₁.add (hf.divide hN)).add (hu.divide hA)).add hv).scale
    (by positivity : 0 ≤ 2*W*√N*A^delta p)
  obtain ⟨hi,hb⟩ := hc.dominate hm (by
    filter_upwards [hg] with z hz
    obtain ⟨h,hf⟩ := hz
    have hu := h.1
    have hn : 0 ≤ f z/N := by positivity
    have ha : 0 ≤ u z^2/A := by positivity
    have hv : 0 ≤ (|w z|/W)^p := by positivity
    rw [abs_of_nonneg (by positivity : 0 ≤ |w z| *(√(f z)*u z))]
    exact triple hp hN hA hw (by positivity) h (by linarith) (by linarith) (by linarith))
  exact ⟨hi,(le_abs_self _).trans hb⟩

end Truncated
end
end LSV.Calibration.CIR
