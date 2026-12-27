/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionTensor

/-!
# The four conditional coordinates in the scalar equation (40)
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

open LSV.Interval (Balance DominatedLimit Point point measurable_point)
open Tensor (Regular generator)
open Young (R S draw)
variable {u f : ℝ → ℝ}

namespace Projection


def reaction (P : Parameters) (f : ℝ → ℝ) (y : ℝ) :=
  P.generator y (deriv f y) (deriv (deriv f) y)

def timesId (f : ℝ → ℝ) (y : ℝ) := y*f y

theorem timesId_regular (hf : Regular f) : Regular (timesId f) :=
  ⟨contDiff_id.mul hf.1,hf.2.mul_left⟩

theorem reaction_regular (P : Parameters) (hf : Regular f) : Regular (reaction P f) := by
  refine ⟨?_,hf.slope.2.mul_left.add hf.slope.slope.2.mul_left⟩
  have hh := hf.slope.1
  have hk := hf.slope.slope.1
  unfold reaction Parameters.generator Parameters.drift
  fun_prop

def diffusion (D : Market) (f : ℝ → ℝ) (z : ℝ × ℝ) (a : Sample) :=
  D.a z/2*S f a

def cross (D : Market) (P : Parameters) (f : ℝ → ℝ) (z : ℝ × ℝ) (a : Sample) :=
  D.ρ z*P.σ*√(D.a z) / √a.mean * R (timesId (deriv f)) a

def column (D : Market) (P : Parameters) (u f : ℝ → ℝ) (z : ℝ × ℝ) (a : Sample) :=
  u z.2 * R (reaction P f) a +
  (deriv (deriv u) z.2 - deriv u z.2) * diffusion D f z a +
  deriv u z.2 * cross D P f z a

def raw (D : Market) (P : Parameters) (u f : ℝ → ℝ) (z : ℝ × ℝ) (a : Sample) (y : ℝ) :=
  u z.2 * reaction P f y +
  ((deriv (deriv u) z.2 - deriv u z.2)*(D.a z/2)/a.mean) * timesId f y +
  (deriv u z.2*(D.ρ z*P.σ*√(D.a z)/√a.mean)) * timesId (deriv f) y

theorem raw_average (D : Market) (P : Parameters) (u : ℝ → ℝ) (hf : Regular f)
    (z : ℝ × ℝ) (a : Sample) (ha : Rigidity.Admissible a.state) :
    (∫ y, raw D P u f z a y ∂draw a) = column D P u f z a := by
  have hi {g : ℝ → ℝ} (hg : Regular g) : Integrable g (draw a) :=
    (ofCompactSupport g hg.1.continuous hg.2).integrable _
  have h₁ := (hi (reaction_regular P hf)).const_mul (u z.2)
  have h₂ := (hi (timesId_regular hf)).const_mul
    ((deriv (deriv u) z.2 - deriv u z.2)*(D.a z/2)/a.mean)
  have h₃ := (hi (timesId_regular hf.slope)).const_mul
    (deriv u z.2*(D.ρ z*P.σ*√(D.a z)/√a.mean))
  unfold raw
  rw [integral_add (h₁.fun_add h₂) h₃,integral_add h₁ h₂]
  simp_rw [integral_const_mul]
  have he : (∫ y, timesId f y ∂draw a) = a.mean*S f a := Young.numerator f a ha
  rw [he,column,cross,diffusion,R,R]
  have hh : 0 < a.mean := ha.bias.positive
  field_simp

theorem raw_eq {p : Cylinder → ℝ} {a : Sample} {z : ℝ × ℝ} {y : ℝ}
    (P : Parameters) (u f : ℝ → ℝ) (ht : z.1 ∈ Icc 0 D.T) (hy : 0 < y)
    (he : a.mean = Physical.mean p z) :
    generator D P p u f (point (z,y)) = raw D P u f z a y := by
  have hd : 0 ≤ D.a z := (D.H.positive.trans_le (D.H.bounds _ ht _).1).le
  have hh := Physical.mean_pos p z
  simp only [generator,Physical.covariance,Physical.price,Physical.variance,point,
    cylinderPoint,Market.data,raw,reaction,Parameters.generator,timesId,he,
    Real.sqrt_div (mul_nonneg hd hy.le),Real.sqrt_mul hd,mul_pow,Real.sq_sqrt hy.le]
  have hh' := sqrt_pos_of_pos hh
  field_simp
  rw [Real.sq_sqrt hy.le]
  ring

end Projection

end FirstMoment

end
end LSV.Calibration.CIR
