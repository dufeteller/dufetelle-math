/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicFlowJump
import LSV.Calibration.CIR.SmoothWork

/-!
# The factor source in (10.5) and the second estimate of (10.6)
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


def reaction (z : ℝ × ℝ) :=
  ∫ y, SmoothCut.reaction n P y * U.h.conditional (z,y) ∂ray

theorem reaction_meas : Measurable (U.reaction n) :=
  (((SmoothCut.reaction_meas n P).comp measurable_snd).mul
    U.h.conditional_measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem reaction_identity {Q : Profile P.ν}
    (hz : U.h.Fibre z) (he : Q.u =ᵐ[ray] fun y => U.h.conditional (z,y)) :
    Integrable (fun y => SmoothCut.reaction n P y * U.h.conditional (z,y)) ray ∧
    U.reaction n z = -(P.σ^2/2)*SmoothCut.work Q n - P.κ*U.mix n z := by
  obtain ⟨hl,hu⟩ := SmoothCut.work_identity Q n
  let g (y : ℝ) := (P.ν*deriv (θ P.ν n) y+y*deriv (deriv (θ P.ν n)) y)*Q.u y
  let c (y : ℝ) := U.cross n (z,y)
  have hc : Integrable c ray := (U.cross_bounds n hz).1
  have hh : (fun y => SmoothCut.reaction n P y * U.h.conditional (z,y)) =ᵐ[ray]
      fun y => P.σ^2/2*g y - P.κ*c y := by
    filter_upwards [he] with y hy
    dsimp only [g,c,cross]
    rw [SmoothCut.reaction_eq,hy]
    ring
  refine ⟨((hl.const_mul _).sub (hc.const_mul _)).congr hh.symm,?_⟩
  have hi : Integrable g ray := hl
  have he' : (∫ y, g y ∂ray) = -SmoothCut.work Q n := hu
  rw [reaction,integral_congr_ae hh,integral_sub (hi.const_mul _) (hc.const_mul _),
    integral_const_mul,integral_const_mul,he',neg_mul,mul_neg]
  rfl

def sourceCost (P : Parameters) := P.σ^2/2*(2*C P.ν)+P.κ*(2*C P.ν)

theorem source_pos (P : Parameters) : 0 < sourceCost P := by
  have hs := P.hs
  have hk := P.hk
  have hc := SmoothCut.pos P.ν
  unfold sourceCost
  positivity

theorem reaction_six : ∀ᵐ z ∂(D.model P).base,
    Integrable (fun y => SmoothCut.reaction n P y * U.h.conditional (z,y)) ray ∧
    |U.reaction n z| ≤ sourceCost P * (1+√(U.I z / radius n)) := by
  filter_upwards [U.profiles,U.h.fibres,U.values] with z hq hz hv
  obtain ⟨Q,he,_,hi⟩ := hq
  obtain ⟨hl,hu⟩ := U.reaction_identity n hz he
  refine ⟨hl,?_⟩
  have hc := SmoothCut.pos P.ν
  have hk := P.hk
  have hm := (U.cross_bounds n hz).2.1.trans
    (mul_le_of_le_one_right (by positivity) (U.nearZero_bounds n hv).2)
  rw [hu,← hi]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ P.σ^2/2),abs_of_pos hk]
  refine (add_le_add (mul_le_mul_of_nonneg_left (SmoothCut.work_estimate Q n) (by positivity))
    (mul_le_mul_of_nonneg_left hm hk.le)).trans ?_
  unfold sourceCost
  nlinarith only [show 0 ≤ P.σ^2/2*(2*C P.ν) by positivity,
    show 0 ≤ P.κ*(2*C P.ν)*√(Q.I/radius n) by positivity]

end Quadratic.Construction
end
end LSV.Calibration.CIR
