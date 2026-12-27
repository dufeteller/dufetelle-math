/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Scales

/-!
# Locally finite smooth series for the first-moment potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace Plain.Scales
variable (S : Scales) {y : ℝ}

def series (f : ℝ → ℝ → ℝ) (y : ℝ) := ∑' n, f (S.R n) y

def U (y : ℝ) := 1+y+S.series ramp y
def first (y : ℝ) := 1+S.series step y
def second := S.series (fun r => deriv (step r))

variable {f g : ℝ → ℝ → ℝ}

theorem truncate (hf : ∀ r > 0, ∀ z < r, f r z = 0) {N : ℕ} (hy : y < S.R N) :
    S.series f y = ∑ n ∈ Finset.range N, f (S.R n) y :=
  tsum_eq_sum fun n hn => hf _ (S.pos n) y (hy.trans_le
    (S.strict.monotone (le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))))

theorem summable (hf : ∀ r > 0, ∀ z < r, f r z = 0) (y : ℝ) :
    Summable (fun n => f (S.R n) y) := by
  obtain ⟨N,hN⟩ := (S.tends.eventually (eventually_gt_atTop y)).exists
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn => hf _ (S.pos n) y
    ((show y < S.R N from hN).trans_le
      (S.strict.monotone (le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))))

theorem differentiate (hf : ∀ r > 0, ∀ z < r, f r z = 0)
    (hg : ∀ r > 0, ∀ z < r, g r z = 0)
    (h : ∀ r > 0, HasDerivAt (f r) (g r y) y) :
    HasDerivAt (S.series f) (S.series g y) y := by
  obtain ⟨N,hN⟩ := (S.tends.eventually (eventually_gt_atTop y)).exists
  change y < S.R N at hN
  rw [S.truncate hg hN]
  refine (HasDerivAt.fun_sum (u := Finset.range N)
    (fun n _ => h _ (S.pos n))).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hN] with z hz
  exact S.truncate hf hz

theorem derivative (y : ℝ) : HasDerivAt S.U (S.first y) y :=
  ((hasDerivAt_id' y).const_add (1:ℝ)).add (S.differentiate
    (fun _ hr _ hz => ramp_zero hr hz.le) (fun _ hr _ hz => step_zero hr hz.le)
    (fun _ _ => ramp_derivative _ _))

theorem derivative₂ (y : ℝ) : HasDerivAt S.first (S.second y) y :=
  (S.differentiate (g := fun r => deriv (step r)) (fun _ hr _ hz => step_zero hr hz.le)
    (fun _ hr _ hz => deriv_zero hr (.inl hz))
    (fun r _ => ((step_smooth r).differentiable (by simp) y).hasDerivAt)).const_add 1

theorem continuous : Continuous S.U :=
  continuous_iff_continuousAt.mpr fun _ => (S.derivative _).continuousAt

theorem growth (hy : 0 ≤ y) : 1+y ≤ S.U y :=
  le_add_of_nonneg_right (tsum_nonneg (fun _ => ramp_nonneg _ hy))

def potential : Potential :=
  Potential.plain S.U S.continuous.measurable S.continuous.continuousOn (fun _ => S.growth)

theorem slope_lower (y : ℝ) : 1 ≤ S.first y :=
  le_add_of_nonneg_right (tsum_nonneg fun _ => smoothTransition.nonneg _)

theorem slope_upper {N : ℕ} (hy : y < (2:ℝ)^N) : S.first y ≤ 1+(N:ℝ) := by
  rw [first,S.truncate (fun _ hr _ hz => step_zero hr hz.le) (hy.trans_le (S.large N))]
  exact add_le_add le_rfl ((Finset.sum_le_sum (fun n _ => smoothTransition.le_one _)).trans_eq
    (by simp))

end Plain.Scales

end
end LSV.Calibration.CIR
