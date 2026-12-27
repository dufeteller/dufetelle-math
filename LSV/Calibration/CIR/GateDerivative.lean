/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GateSpace
import LSV.Calibration.CIR.GateVariation

/-!
# Three terms in the derivative of the truncated time-weighted test
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Flux (radius radius_pos radius_le radius_limit)
namespace Gate
variable {ψ e : Field} {T c d K x t r : ℝ} {m n : ℕ}


def keep (T : ℝ) (n : ℕ) (z : ℝ × ℝ) := mask T (edge T n) z.1 * space n z.2
def spill (T : ℝ) (n : ℕ) (z : ℝ × ℝ) := mask T (edge T n) z.1 * deriv (space n) z.2
def ends (T : ℝ) (m n : ℕ) (z : ℝ × ℝ) :=
  deriv (weight T m (edge T n)) z.1 * space n z.2

theorem mask_smooth (T r : ℝ) : ContDiff ℝ ∞ (mask T r) :=
  (Plain.step_smooth r).mul (fall_smooth T r)

theorem keep_meas (T : ℝ) (n : ℕ) : Measurable (keep T n) :=
  (((mask_smooth T _).continuous.measurable.comp measurable_fst).mul
    ((space_smooth n).continuous.measurable.comp measurable_snd))

theorem spill_meas (T : ℝ) (n : ℕ) : Measurable (spill T n) :=
  (((mask_smooth T _).continuous.measurable.comp measurable_fst).mul
    ((measurable_deriv _).comp measurable_snd))

theorem ends_meas (T : ℝ) (m n : ℕ) : Measurable (ends T m n) :=
  (((measurable_deriv _).comp measurable_fst).mul
    ((space_smooth n).continuous.measurable.comp measurable_snd))

theorem keep_bound (T : ℝ) (n : ℕ) (z : ℝ × ℝ) : ‖keep T n z‖ ≤ 1 := by
  rw [keep,norm_mul,Real.norm_of_nonneg (mask_range ..).1,Real.norm_of_nonneg (space_range ..).1]
  exact (mul_le_of_le_one_left (space_range ..).1 (mask_range ..).2).trans (space_range ..).2

theorem spill_bound {B : ℝ} (hb : ∀ n x, |deriv (space n) x| ≤ B*radius n)
    (T : ℝ) (n : ℕ) (z : ℝ × ℝ) : ‖spill T n z‖ ≤ B*radius n := by
  rw [spill,norm_mul,Real.norm_of_nonneg (mask_range ..).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mask_range ..).2).trans (hb n _)

theorem expand (hT : 0 < T) (he : ∀ z ∈ slab (Ioo 0 T), ContDiffAt ℝ ∞ e z)
    (D F R : Field) (m n : ℕ) {z : ℝ × ℝ} (hz : z ∈ slab (Ioo 0 T)) :
    let ψ := test T m n e
    Chain.tested ψ (time ψ) (price ψ) D F R z =
      z.1^m*(keep T n z*Chain.tested e (time e) (price e) D F R z -
        spill T n z*(e z*F z)) + ends T m n z*(e z*D z) := by
  have ha := test_smooth hT m n he
  have hb := ((weight_smooth T m (edge T n)).differentiable (by simp) z.1).hasDerivAt
  have hc := ((space_smooth n).differentiable (by simp) z.2).hasDerivAt
  have hu := (ht (ha.contDiffAt (x := z))).unique
    ((hb.mul_const (space n z.2)).mul (ht (he z hz)))
  have hv := (hx (ha.contDiffAt (x := z))).unique
    ((hc.const_mul (weight T m (edge T n) z.1)).mul (hx (he z hz)))
  dsimp only [Chain.tested]
  rw [hu,hv,test,keep,spill,ends,weight_eq]
  ring


end Gate

end
end LSV.Calibration.CIR
