/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootTranslation

/-!
# Recover a translation bound after truncating large means
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S R : Slice)

theorem rootDistance_comm (r : ℝ) : S.rootDistance R r = R.rootDistance S r := by
  unfold rootDistance
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ Ici r
  · rw [tiltGapSquare,tiltGapSquare,indicator_of_mem hy,indicator_of_mem hy,sub_sq_comm]
  · rw [tiltGapSquare,tiltGapSquare,indicator_of_notMem hy,indicator_of_notMem hy]

def tailError (r L : ℝ) := 2*S.low r + 2/L*S.M

theorem tailError_nonneg (r : ℝ) {L : ℝ} (hL : 0 < L) : 0 ≤ S.tailError r L :=
  add_nonneg (mul_nonneg two_pos.le (S.low_nonneg _)) (mul_nonneg (by positivity) S.M_pos.le)

theorem truncate_ordered {L r : ℝ} (hr : 0 < r) (hL : 0 < L) (hm : S.M ≤ R.M) :
    S.distance R ≤ S.tailError r L + 4*L/r*S.rootDistance R r := by
  have hp := S.M_pos
  by_cases hs : S.M ≤ L
  · refine (S.recovery R hr hm).trans (add_le_add (le_add_of_nonneg_right ?_) ?_)
    · positivity
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hr.le) (sqrt_nonneg _)
  have he : 2 ≤ 2/L*S.M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith
  exact (S.distance_le_two R).trans ((he.trans
    (le_add_of_nonneg_left (mul_nonneg two_pos.le (S.low_nonneg _)))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (sqrt_nonneg _))))

theorem truncate {L r : ℝ} (hr : 0 < r) (hL : 0 < L) :
    S.distance R ≤ S.tailError r L + R.tailError r L + 4*L/r*S.rootDistance R r := by
  rcases le_total S.M R.M with hm|hm
  · exact (S.truncate_ordered R hr hL hm).trans
      (add_le_add_left (le_add_of_nonneg_right (R.tailError_nonneg _ hL)) _)
  rw [S.distance_comm R,S.rootDistance_comm R]
  exact (R.truncate_ordered S hr hL hm).trans
    (add_le_add_left (le_add_of_nonneg_left (S.tailError_nonneg _ hL)) _)

end Slice

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem root_linear {r a b d : ℝ} (hr : 0 < r) (hab : a ≤ b) (hd : d ∈ Icc 0 1)
    (hi : IntegrableOn (fun x => A.X (t,v,x)) (Ioc a (b+1))) :
    IntegrableOn (A.rootMove t v r d) (Ioc a b) ∧
    (∫ x in Ioc a b, A.rootMove t v r d x) ≤
      d*((b-a)+(∫ x in Ioc a (b+1), A.X (t,v,x))/(4*A.U.mode.w r)) := by
  obtain ⟨hj,hh⟩ := A.root_translation t v hr hab hd hi
  obtain ⟨hk,he⟩ := integral_product_bound (integrable_const 1) hj
    (A.rootMove_measurable t v r d).aestronglyMeasurable
    (ae_of_all _ fun x => ⟨zero_le_one,sq_nonneg _,by simp⟩)
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_one] at he
  have hw := mul_pos (by norm_num : (0:ℝ) < 4) (A.U.mode.bounds hr).1
  have hu := (le_div_iff₀' hw).mpr hh
  rw [mul_div_assoc] at hu
  let I := (∫ x in Ioc a (b+1), A.X (t,v,x))/(4*A.U.mode.w r)
  have hp : 0 ≤ I := div_nonneg (integral_nonneg (fun _ => A.X_nonneg _)) hw.le
  have h₁ := sub_nonneg.mpr hab
  refine ⟨hk,le_of_sq_le_sq (he.trans ((mul_le_mul_of_nonneg_left hu h₁).trans ?_))
    (mul_nonneg hd.1 (add_nonneg h₁ hp))⟩
  change (b-a)*(d^2*I) ≤ (d*((b-a)+I))^2
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h₁ hp]) (sq_nonneg _)

end Stage

end
end LSV.Calibration.CIR
