/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionJump

/-!
# All six localized estimates with exponent one half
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

variable {c B H : ℝ}


variable (s : Dynamic.Tuning p (1/2) (decay P))

def dispersionExpenses (P : Parameters) (T u p K H c : ℝ) (m : ℕ) : Finset ℝ :=
  {1, mass T m+2+H, boundaryCost P T m, (3*C P.ν)^p*K, lag P, dispersionCost P u c,
    4*rateCost P u*(mass T m+2+H)}

theorem dispersion_estimates (hc : 0 < c) (hd : U.Dispersion c) (hm : P.ν ≤ m) (hH : 0 < H) (hw : Budget U.law U.burden (H*U.N^(1/p)))
    (h : U.InverseMoment p K) (hb : ∀ a ∈ dispersionExpenses P D.T D.H.hi p K H c m, a ≤ B) :
    U.Local n i s B := by
  have hp := s.gt_one
  have hp' := (zero_lt_one.trans hp).le
  have hn := zero_le_one.trans U.one_le
  have hl := zero_le_one.trans (Λ_one n)
  have hr := radius_pos n
  have hi := inv_pos.mpr (radius_pos i)
  have he := U.scale_budget hp hH hw
  have hu := U.boundary_budget n hm
  have hv := U.inverse_budget h
  have ht := U.estimate_thirteen n i (U.total_budget hp hH hw)
  refine ⟨⟨he.integrable,he.upper.trans (mul_le_mul_of_nonneg_right (hb _ (by simp [dispersionExpenses])) hn)⟩,
    ⟨hu.integrable,hu.upper.trans (mul_le_mul_of_nonneg_right (hb _ (by simp [dispersionExpenses])) (by positivity))⟩,
    ⟨hv.integrable,hv.upper.trans (mul_le_mul_of_nonneg_right (hb _ (by simp [dispersionExpenses])) hn)⟩,
    larger (U.estimate_eleven n i hp') (mul_le_mul_of_nonneg_right (hb _ (by simp [dispersionExpenses])) hl)
      (sqrt_nonneg _),
    larger (U.dispersion_twelve n i hc hd hp') (mul_le_mul_of_nonneg_right (hb _ (by simp [dispersionExpenses])) hl)
      (by positivity),⟨ht.integrable,ht.upper.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb _ (by simp [dispersionExpenses])) hl) (sqrt_nonneg _)) hn

end Quadratic.Construction
end
end LSV.Calibration.CIR
