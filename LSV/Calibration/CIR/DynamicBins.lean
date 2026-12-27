/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BinBounds

/-!
# The double telescope over mass levels and boundary radii
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}


def Λ := 1+|log (radius n)|
def size (P : Parameters) := 3+6*C P.ν
def width (P : Parameters) (n : ℕ) := size P * Λ n
def bins (P : Parameters) (n : ℕ) := Finset.range ((Bin.count (width P n)).choose+1)
def piece (z : ℝ × ℝ) := U.layer n z * Bin.f i (log (U.ratio n z))
def jump (z : ℝ × ℝ) := U.piece (n+1) i z - U.piece n i z
def part := ∫ z, U.β z * U.jump n i z ∂U.law

theorem size_one (P : Parameters) : 1 ≤ size P := by unfold size; linarith [SmoothCut.one_le P.ν]
theorem Λ_one : 1 ≤ Λ n := le_add_of_nonneg_right (abs_nonneg _)
theorem width_one (P : Parameters) (n : ℕ) : 1 ≤ width P n := one_le_mul_of_one_le_of_one_le
  (size_one P) (Λ_one n)

theorem log_size (hj : j = n ∨ j = n+1) (hz : U.Values z) :
    |log (U.ratio j z)| ≤ width P n := by
  obtain ⟨hl,hu⟩ := U.ratio_bounds j hz
  have hr := radius_pos n
  have hc := SmoothCut.one_le P.ν
  have hm : U.ratio j z ≤ 6*C P.ν/radius n := by
    refine hu.trans ?_
    rcases hj with rfl|rfl
    · exact div_le_div_of_nonneg_right (by linarith) hr.le
    rw [SmoothCut.next]
    exact le_of_eq (by ring)
  have he := log_le_log (by norm_num : (0:ℝ) < 1/3) hl
  have hh := log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) hl) hm
  rw [one_div,log_inv] at he
  rw [log_div (by linarith) hr.ne'] at hh
  have ht := log_le_sub_one_of_pos (by linarith : 0 < 6*C P.ν)
  have hs := mul_le_mul_of_nonneg_right (size_one P) (abs_nonneg (log (radius n)))
  rw [width,Λ,mul_add,mul_one]
  unfold size at hs ⊢
  exact abs_le.mpr ⟨by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3), abs_nonneg (log (radius n))],by linarith [neg_le_abs (log (radius n))]⟩

theorem piece_meas : Measurable (U.piece n i) :=
  (U.layer_meas _).mul ((Bin.smooth i).continuous.measurable.comp (U.ratio_meas _).log)

theorem jump_meas : Measurable (U.jump n i) :=
  (U.piece_meas _ _).sub (U.piece_meas _ _)

theorem piece_bound (hj : j = n ∨ j = n+1) (hz : U.Values z) :
    |U.piece j i z| ≤ C P.ν * (3*Bin.K*width P n) := by
  have hh := (U.layer_bounds j hz).1
  rw [piece,abs_mul,abs_of_pos hh.1]
  exact mul_le_mul hh.2 (Bin.bounds i (width_one P n) (U.log_size n hj hz)).1
    (abs_nonneg _) (SmoothCut.pos _).le

theorem jump_bound (hz : U.Values z) :
    |U.jump n i z| ≤ 2*(C P.ν * (3*Bin.K*width P n)) := by
  rw [jump,two_mul]
  exact (abs_sub _ _).trans (add_le_add (U.piece_bound n i (.inr rfl) hz)
    (U.piece_bound n i (.inl rfl) hz))

theorem partition (hj : j = n ∨ j = n+1) (hz : U.Values z) :
    (∑ i ∈ bins P n, U.piece j i z) = U.H j z := by
  have ht := ((le_abs_self _).trans (U.log_size n hj hz)).trans (Bin.count (width P n)).choose_spec
  unfold piece bins H
  rw [← Finset.mul_sum,Bin.partition _ ht]

theorem beta_int : Integrable U.β U.law := by
  have hh : MemLp (fun _ => (1:ℝ)) 2 U.law := by
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr ?_
    simpa using U.one_budget.integrable
  have hi : Integrable (fun z => U.β z*1) U.law := (U.F.paid_score U.score).integrable_mul hh
  simpa only [mul_one] using hi

theorem part_int : Integrable (fun z => U.β z * U.jump n i z) U.law := by
  refine U.beta_int.mul_bdd (U.jump_meas n i).aestronglyMeasurable
    (U.paid_values.mono fun _ hz => U.jump_bound n i hz)

theorem partition_contribution : (∑ i ∈ bins P n, U.part n i) = U.contribution n := by
  unfold part
  rw [← integral_finsetSum _ (fun i _ => U.part_int n i),contribution]
  apply integral_congr_ae
  filter_upwards [U.paid_values] with z hz
  rw [← Finset.mul_sum]
  simp only [jump,Finset.sum_sub_distrib,U.partition n (.inr rfl) hz,U.partition n (.inl rfl) hz]

theorem double_telescope (hp : 1 ≤ p) (h : U.InverseMoment p K) :
    Tendsto (fun k => ∑ j ∈ Finset.range k, ∑ i ∈ bins P j, U.part j i) atTop (𝓝 U.singular) := by
  simp_rw [U.partition_contribution]
  exact U.telescope hp h

end Quadratic.Construction
end
end LSV.Calibration.CIR
