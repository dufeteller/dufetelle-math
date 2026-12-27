/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungCoordinates

/-!
# The scalar cross moments in the two diagonal tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)


open Rigidity (diagonal)
variable {f : ℝ → ℝ}

theorem diagonal_coupled (hf : Tensor.Regular f) (z : ℝ × ℝ) :
    diagonal (L.coupled z) f = L.average (fun a => R f a * S f a) z := by
  let k := ofCompactSupport f hf.1.continuous hf.2
  refine (Kernel.integral_comp ((product k k).integrable (L.coupled z))).trans ?_
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [Kernel.prod_apply]
  rw [show (fun y => product k k y) = (fun y : ℝ × ℝ => f y.1*f y.2) from rfl,integral_prod_mul]
  exact mul_comm ..

theorem diagonal_product (hf : Tensor.Regular f) (z : ℝ × ℝ) :
    diagonal ((L.tilted z).prod (L.barycentre z)) f =
      L.average (R f) z * L.average (S f) z := by
  let k := ofCompactSupport f hf.1.continuous hf.2
  unfold Rigidity.diagonal
  change (∫ y, k y.1*k y.2 ∂(L.tilted z).prod (L.barycentre z)) = _
  rw [integral_prod_mul,Kernel.integral_comp (k.integrable (L.tilted z)),
    Kernel.integral_comp (k.integrable (L.barycentre z))]
  exact mul_comm ..

def covariance (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  L.average (fun a => R f a * S f a) z - L.average (R f) z * L.average (S f) z

theorem covariance_meas (hf : Measurable f) : Measurable (L.covariance f) :=
  (L.average_meas ((R_meas hf).mul (S_meas hf))).sub
    ((L.average_meas (R_meas hf)).mul (L.average_meas (S_meas hf)))

theorem covariance_bound (h : ∀ y, ‖f y‖ ≤ C) (z : ℝ × ℝ) :
    ‖L.covariance f z‖ ≤ C*C+C*C := by
  have hc := (norm_nonneg _).trans (h 0)
  refine (norm_sub_le ..).trans (add_le_add (L.average_bound ?_ z) ?_)
  · intro a
    rw [norm_mul]
    exact mul_le_mul (R_bound h a) (S_bound h a) (norm_nonneg _) hc
  rw [norm_mul]
  exact mul_le_mul (L.average_bound (R_bound h) z) (L.average_bound (S_bound h) z)
    (norm_nonneg _) hc

theorem diagonal_of_vanishing (h : ∀ f, Tensor.Regular f →
    ∀ᵐ z ∂base D P μ, L.covariance f z = 0) : L.Diagonal := by
  have he (f) (hf : Tensor.Regular f) : ∀ᵐ z ∂base D P μ,
      diagonal (L.coupled z) f = diagonal ((L.tilted z).prod (L.barycentre z)) f := by
    filter_upwards [h f hf] with z hz
    rw [L.diagonal_coupled hf,L.diagonal_product hf]
    exact sub_eq_zero.mp hz
  have hr (a b : ℚ) (n : ℕ) : Tensor.Regular (Rigidity.probe a b n) :=
    ⟨Rigidity.probe_smooth ..,Rigidity.probe_compact ..⟩
  unfold Diagonal Rigidity.TestsAgree
  simp only [ae_all_iff]
  intro a b c d n
  exact (he _ (hr a b n)).and (he _
    ⟨(hr a b n).1.add (hr c d n).1,(hr a b n).2.add (hr c d n).2⟩)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
