/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDrift

/-!
# Product tests for the joint equation in constant diffusion coordinates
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

open V5 (dx dy)
open FirstMoment
open LSV.Interval (testDx testDy testDx_spec testDy_spec)


def tensor (hu : Regular u) (hv : Regular v) : smoothCompactTests :=
  ⟨fun z => u z.1*v z.2, (hu.1.comp contDiff_fst).mul (hv.1.comp contDiff_snd),by
    have hc : IsCompact (tsupport u ×ˢ tsupport v) :=
      (show IsCompact (tsupport u) from hu.2).prod hv.2
    exact hc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun _ hz => ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
        subset_tsupport _ (right_ne_zero_of_mul hz)⟩) hc.isClosed)⟩

theorem dx_tensor (hu : Regular u) (hv : Regular v) :
    dx (tensor hu hv) = tensor hu.slope hv := by
  apply Subtype.ext
  funext z
  exact (testDx_spec (tensor hu hv) z.1 z.2).unique
    ((hu.1.differentiable (by simp) z.1).hasDerivAt.mul_const (v z.2))

theorem dy_tensor (hu : Regular u) (hv : Regular v) :
    dy (tensor hu hv) = tensor hu hv.slope := by
  apply Subtype.ext
  funext z
  exact (testDy_spec (tensor hu hv) z.1 z.2).unique
    ((hv.1.differentiable (by simp) z.2).hasDerivAt.const_mul (u z.1))

def variance (D : Market) (t x y m : ℝ) := D.a (t,x)*y/m
def cross (D : Market) (t x y m : ℝ) := D.ρ (t,x)*√(variance D t x y m)

theorem cross_rule (D : Market) (P : Parameters) {m : ℝ}
    (ht : t ∈ Icc 0 D.T) (hy : 0 < y) (x : ℝ) :
    FirstMoment.Projection.b D P (t,x)/√m*y*deriv (coordinate P) y = cross D t x y m := by
  have ha := (D.H.positive.trans_le (D.H.bounds t ht x).1).le
  rw [cross,variance,Real.sqrt_div (mul_nonneg ha hy.le),Real.sqrt_mul ha,
    FirstMoment.Projection.b]
  calc
    _ = D.ρ (t,x)*(√(D.a (t,x))*√y/√m)*(P.σ*√y*deriv (coordinate P) y) := by
      linear_combination -(D.ρ (t,x)*P.σ*√(D.a (t,x))/√m*deriv (coordinate P) y) * Real.sq_sqrt hy.le
    _ = _ := by rw [noise_one P hy,mul_one]

def test (P : Parameters) (hu : Regular u) (hv : Regular v) (hi : interior v) :=
  tensor hu (composite P hv hi)

theorem formula (D : Market) (P : Parameters) (hu : Regular u) (hv : Regular v)
    (hi : interior v) (ht : t ∈ Icc 0 D.T) (hy : 0 < y) (x m : ℝ) :
    2*Joint.raw D P (test P hu hv hi) (t,x) m y =
      variance D t x y m * ((deriv (deriv u) x - deriv u x)*v (coordinate P y)) +
      u x*(2*drift P y*deriv v (coordinate P y) + deriv (deriv v) (coordinate P y)) +
      2*cross D t x y m * deriv u x * deriv v (coordinate P y) := by
  rw [← chain P hv hy,← cross_rule D P ht hy x]
  simp only [Joint.raw,test,Joint.fibre,Joint.reaction,Joint.weighted,Joint.slope,
    dx_tensor,dy_tensor]
  simp only [tensor,Function.comp_apply,Parameters.generator,variance,
    FirstMoment.Projection.v,deriv_comp _ (hv.1.differentiable (by simp) _)
      (coord_deriv P hy).differentiableAt]
  ring

end InteriorDensity


end
end LSV.Calibration.CIR
