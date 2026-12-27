/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicSlices

/-!
# Identifying each term of the tensor generator on the physical price fibres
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

open Tensor (lift generator observable Regular)
open LSV.Interval (Point sliceAverage)
variable {u : ℝ → ℝ} {t : ℝ}


def raw (u : ℝ → ℝ) (z : ℝ × ℝ) :=
  u z.2 * U.reaction n z + (deriv (deriv u) z.2-deriv u z.2)*D.a z/2 * U.Z n z +
    deriv u z.2*corr D P z/√(U.M z) * U.mix n z

theorem covariance_eq (ht : z.1 ∈ Ioc 0 D.T) {y : ℝ} (hy : 0 < y) :
    Physical.covariance D P U.h.p (z.1,z.2,y) = corr D P z/√(U.M z)*y := by
  have ha : 0 < D.a z := D.H.positive.trans_le (D.H.bounds _ (Ioc_subset_Icc_self ht) _).1
  change D.ρ z*(P.σ*√y)*√(D.a z*y/U.M z) = _
  rw [Real.sqrt_div' _ (Physical.mean_pos _ _).le,Real.sqrt_mul ha.le,corr]
  calc
    _ = D.ρ z*P.σ*√(D.a z)/√(U.M z)*(√y)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hy.le]

theorem raw_fibre (u : ℝ → ℝ) (ht : z.1 ∈ Ioc 0 D.T) (hz : U.h.Fibre z)
    (hi : Integrable (fun y => SmoothCut.reaction n P y * U.h.conditional (z,y)) ray) :
    (∫ y, generator D P U.h.p u (lift P.ν n) (z.1,z.2,y) * U.h.conditional (z,y) ∂ray) =
      U.raw n u z := by
  have hj := (U.density_row (testWeight P n) hz).1
  have hk := (U.cross_bounds n hz).1
  rw [raw,reaction,Z,S,mix,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _),
    ← integral_add ((hi.const_mul _).fun_add (hj.const_mul _)) (hk.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hz.horizontal,ae_restrict_mem measurableSet_Ioi] with y he hy
  have hp : 0 < y := hy
  have hv := Tensor.agree P.ν n hp.le
  dsimp only [generator,density,testWeight,cross]
  rw [hv.eq_of_nhds,hv.deriv_eq,hv.deriv.deriv_eq,U.covariance_eq ht hp]
  change U.root (z,y)^2 = y*U.h.conditional (z,y)/U.M z at he
  rw [he]
  have hη : (D.data P).eta (z.1,z.2,y)^2 = P.σ^2*y := by
    change (P.σ*√y)^2 = _
    rw [mul_pow,sq_sqrt hp.le]
  have hX : Physical.price D U.h.p (z.1,z.2,y) = D.a z*y/U.M z := rfl
  have hY : (D.data P).b (z.1,z.2,y) = P.drift y := rfl
  rw [hX,hY,hη,SmoothCut.reaction,Parameters.generator]
  ring

theorem trace_raw (hu : Regular u) :
    ∀ᵐ t ∂Fisher.times D.T, HasDerivAt (U.traceMass n u)
      (∫ x, U.F.q.q (t,x)*U.raw n u (t,x)) t := by
  have hs := U.h.slices
  have he := U.reaction_six n
  have hf := U.h.fibres
  rw [show (D.model P).clock = Fisher.times D.T from (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm] at hs
  rw [Sequence.base_plane] at he hf
  filter_upwards [hs,ae_restrict_mem measurableSet_Ioc,(U.temporal n hu).2,
    Measure.ae_ae_of_ae_prod hf,Measure.ae_ae_of_ae_prod he] with t ht ht' ha hh hj
  have hd := ha.2
  rw [traceRate,U.tested_slice ht' ht ha.1] at hd
  refine hd.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards [hh,hj] with x hx hx'
  rw [U.raw_fibre n u ht' hx hx'.1]

end Quadratic.Construction
end
end LSV.Calibration.CIR
