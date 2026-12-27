/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Frame

/-!
# Quadratic confinement in the unweighted construction
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Quadratic
variable (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)}


/-- The extra constant enforces the library normalization U ≥ 1 + y.
All the derivatives are those of 1 + y². -/
def potential : Potential where
  mode := .plain
  U y := 2+y^2
  measurable := by fun_prop
  continuous := by fun_prop
  growth y _ := by nlinarith [sq_nonneg (y-1)]
  edge h := nomatch h

theorem initial (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    potential.Initial μ := ⟨hy,(integrable_const (2:ℝ)).add hi⟩

theorem superlinear : Tendsto (fun z => potential.U z/z) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop K] with z hz hk
  rw [le_div_iff₀ hz]
  change K*z ≤ 2+z^2
  nlinarith

def linear := 2*P.κ*P.θ+P.σ^2

theorem linear_pos : 0 < linear P :=
  add_pos (mul_pos (mul_pos two_pos P.hk) P.ht) (sq_pos_of_pos P.hs)

theorem identity (y : ℝ) :
    P.generator y (2*y) 2 = linear P * y - 2*P.κ*y^2 := by
  unfold Parameters.generator Parameters.drift linear
  ring

def barrier : Barrier P potential where
  slope y := 2*y
  curvature _ := 2
  first y _ := by
    change HasDerivAt (fun z => 2+z^2) (2*y) y
    simpa using ((hasDerivAt_pow 2 y).const_add 2)
  second y _ := by simpa using (hasDerivAt_id' y).const_mul 2
  measurable := by unfold Parameters.generator Parameters.drift;fun_prop
  growth := by
    refine ⟨0,2,linear P+2*P.κ,P.positive,two_pos,fun y hy => ?_⟩
    rw [identity,Weighted.R,neg_zero,rpow_zero,rpow_two]
    have hk := P.hk
    have hl := linear_pos P
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
    nlinarith [mul_nonneg hl.le (sq_nonneg (y-1)),mul_nonneg hl.le (sq_nonneg y)]

theorem polynomial : (barrier P).Polynomial where
  value := (Mode.Growth.const 2).add Mode.Growth.id.sq
  first := (Mode.Growth.const 2).mul Mode.Growth.id
  second := Mode.Growth.const 2

def driftBound := (linear P)^2/(8*P.κ)

theorem drift_bound (y : ℝ) : (barrier P).drift y ≤ driftBound P := by
  change P.generator y (2*y) 2 ≤ _
  rw [identity,driftBound,le_div_iff₀ (mul_pos (by norm_num) P.hk)]
  linarith only [sq_nonneg (linear P-4*P.κ*y)]

end Quadratic
end
end LSV.Calibration.CIR
