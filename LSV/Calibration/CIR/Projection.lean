/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Moments

/-!
# Penalized moment inversion and strict dual optimality in Section 4.3
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open LSV.Interval (corrected corrected_surjective)
variable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) {ε : ℝ} (m : ι → ℝ)

def dual (ε : ℝ) (m v : ι → ℝ) := (∑ i, v i*m i) - A.Z Q t v - ε/2 * ∑ i, (v i)^2

theorem corrected_unique (hε : 0 < ε) : ∃! v, corrected (A.raw Q t) ε v = m := by
  obtain ⟨v,hv⟩ := corrected_surjective (A.raw_continuous Q t) A.B
    (A.raw_bound Q t) hε m
  exact ⟨v,hv,fun _ h => (A.monotone Q t).injective hε (h.trans hv.symm)⟩

def optimizer (hε : 0 < ε) := Classical.choose (A.corrected_unique Q t m hε)

theorem corrected_eq (hε : 0 < ε) :
    corrected (A.raw Q t) ε (A.optimizer Q t m hε) = m :=
  (Classical.choose_spec (A.corrected_unique Q t m hε)).1

theorem optimizer_bound (hε : 0 < ε) :
    ε * ‖A.optimizer Q t m hε‖ ≤ ‖m‖ + ‖A.B‖ := by
  let v := A.optimizer Q t m hε
  have he : ε • v = m - A.raw Q t v := by
    funext i
    have hh : A.raw Q t v i + ε * v i = m i := congrFun (A.corrected_eq Q t m hε) i
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← hh,add_sub_cancel_left]
  have hu := norm_sub_le m (A.raw Q t v)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hε] at hu
  exact hu.trans (add_le_add_right ((pi_norm_le_iff_of_nonneg (norm_nonneg A.B)).mpr
    fun i => (A.raw_bound Q t v i).trans (norm_le_pi_norm A.B i)) _)

theorem dual_gap (hε : 0 < ε) (w : ι → ℝ) :
    let v := A.optimizer Q t m hε
    ε/2 * (∑ i, (w i - v i)^2) ≤ A.dual Q t ε m v - A.dual Q t ε m w := by
  intro v
  have he (i : ι) : A.raw Q t v i + ε * v i = m i := congrFun (A.corrected_eq Q t m hε) i
  have hh : (∑ i, (w i - v i) * A.raw Q t v i) - ε/2 * (∑ i, (w i - v i)^2) =
      (∑ i, w i*m i) - (∑ i, v i*m i) + ε/2 * (∑ i, (v i)^2) - ε/2 * (∑ i, (w i)^2) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← he]
    ring
  unfold dual
  linarith only [A.supporting Q t v w,hh]

theorem maximum (hε : 0 < ε) (w : ι → ℝ) :
    let v := A.optimizer Q t m hε
    A.dual Q t ε m w ≤ A.dual Q t ε m v ∧
      (A.dual Q t ε m w = A.dual Q t ε m v → w = v) := by
  intro v
  have hh := A.dual_gap Q t m hε w
  refine ⟨sub_nonneg.mp ((by positivity : 0 ≤ ε/2 * (∑ i, (w i-v i)^2)).trans hh),?_⟩
  intro he
  have hz : (∑ i, (w i-v i)^2) = 0 := by
    have h₀ : ε/2 * (∑ i, (w i-v i)^2) = 0 := by
      exact le_antisymm (hh.trans_eq (sub_eq_zero.mpr he.symm)) (by positivity)
    exact (mul_eq_zero.mp h₀).resolve_left (half_pos hε).ne'
  funext i
  have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu)

end Stage

end
end LSV.Calibration.CIR
