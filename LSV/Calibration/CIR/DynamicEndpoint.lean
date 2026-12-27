/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GateLimit
import LSV.Calibration.CIR.DynamicGlobal
import LSV.Calibration.CIR.DynamicClassical

/-!
# An endpoint bound using the price marginal without invoking any conditional time traces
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

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}


theorem price_ac : U.F.prices ≪ U.law :=
  (show U.F.prices ≪ Fisher.plane D.T from by
    rw [← Sequence.base_plane D P]
    exact U.F.prices_ac).trans U.plane_ac

theorem ends_bound {f : Field} {B : ℝ} (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable f U.F.prices) (hf : ∀ᵐ z ∂U.law, |f z| ≤ B) :
    Integrable (fun z => Gate.ends D.T U.F.m n z*f z) U.F.prices ∧
    |∫ z, Gate.ends D.T U.F.m n z*f z ∂U.F.prices| ≤ 2*D.T^U.F.m*B := by
  let g := deriv (Gate.weight D.T U.F.m (Gate.edge D.T n))
  have hg : Measurable g := measurable_deriv _
  obtain ⟨hi,hh⟩ := Gate.variation D.pos (Gate.edge_pos D.pos n) U.F.m
  have hc := U.F.price_bound (g := fun z => |g z.1|)
    (hg.comp measurable_fst).norm hi (ae_of_all _ fun t =>
      ⟨fun _ => abs_nonneg _,integrable_const |g t|,by simp [g]⟩)
  have he : ∀ᵐ z ∂U.F.prices, ‖Gate.ends D.T U.F.m n z*f z‖ ≤ |g z.1| * B := by
    filter_upwards [U.price_ac.ae_le hf] with z hz
    rw [Gate.ends,norm_mul,norm_mul,Real.norm_of_nonneg (Gate.space_range ..).1]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (Gate.space_range ..).2)
      hz (norm_nonneg _) (abs_nonneg _)
  have hj : Integrable (fun z => Gate.ends D.T U.F.m n z*f z) U.F.prices :=
    (hc.1.mul_const B).mono' ((Gate.ends_meas ..).aestronglyMeasurable.mul hm) he
  refine ⟨hj,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hj.norm (hc.1.mul_const B) he).trans ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hc.2.trans hh) hB

theorem transfer_error {f g a : Field} {B : ℝ} (hB : 0 ≤ B)
    (hf : Integrable f U.law) (hg : Integrable g U.law)
    (hm : AEStronglyMeasurable a U.F.prices) (ha : ∀ᵐ z ∂U.law, |a z| ≤ B)
    (h : ∀ j, (∫ z, z.1^U.F.m*Gate.inside D.T j f g z +
        Gate.ends D.T U.F.m j z*a z ∂U.F.prices) = 0) :
    |∫ z, f z ∂U.law| ≤ 2*D.T^U.F.m*B := by
  obtain ⟨hi,hl⟩ := Gate.limit U.interior_dates hf hg
  refine le_of_tendsto hl.abs ?_
  refine Eventually.of_forall fun j => ?_
  obtain ⟨hj,hk⟩ := U.ends_bound j hB hm ha
  have hh := h j
  rw [integral_add ((U.F.paid_transfer _).1.mp (hi j)) hj] at hh
  rw [law,(U.F.paid_transfer _).2,eq_neg_of_add_eq_zero_left hh,abs_neg]
  exact hk

end Quadratic.Construction
end
end LSV.Calibration.CIR
