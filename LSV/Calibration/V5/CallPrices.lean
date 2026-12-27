/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Theorem

/-!
# European call prices are independent of the chosen volatility model
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


open LSV.Interval.Clock
namespace Solution

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} (S : Solution H B μ Q)

def call (t : Icc (0:ℝ) d.T) (K : ℝ) :=
  ∫ z, max (exp (z t).1 - K) 0 ∂(S.law : Measure (Paths d.T))

theorem call_integrable (t : Icc (0:ℝ) d.T) {K : ℝ} (hk : 0 ≤ K) :
    Integrable (fun z => max (exp (z t).1 - K) 0) (S.law : Measure (Paths d.T)) := by
  refine (S.price.integrable t).mono'
    ((((ContinuousMap.measurable_eval t).fst.exp.sub measurable_const).max
      measurable_const).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hk) (exp_pos _).le

/-- Formula (E2) holds at each maturity, including time zero. -/
theorem call_price (t : Icc (0:ℝ) d.T) (K : ℝ) :
    S.call t K = ∫ x, max (exp x-K) 0 ∂(Q t.val : Measure ℝ) := by
  rw [← S.projected t,integral_map (ContinuousMap.measurable_eval t).fst.aemeasurable
    (show Measurable (fun x => max (exp x-K) 0) by fun_prop).aestronglyMeasurable]
  rfl

include S in
theorem initial_projection : Q 0 = μ.map Prod.fst := by
  apply Subtype.ext
  change (Q (origin d).val : Measure ℝ) = (μ.map Prod.fst : Measure ℝ)
  rw [← S.projected (origin d),ProbabilityMeasure.toMeasure_map,← S.initial,
    Measure.map_map measurable_fst (ContinuousMap.measurable_eval (origin d))]
  rfl

/-- The factor intervals, joint initial laws and noise coefficients may differ. -/
theorem same_calls {e : Data} {E : Directions e} {V : Potential e}
    {C : Bounds V E} {A : Target e} {ν : ProbabilityMeasure (ℝ × ℝ)}
    {R : ℝ → ProbabilityMeasure ℝ} (W : Solution A C ν R)
    (ht : d.T = e.T) (ha : d.a = e.a) (h₀ : μ.map Prod.fst = ν.map Prod.fst)
    (t : Icc (0:ℝ) d.T) (K : ℝ) :
    S.call t K = W.call ⟨t.val,ht ▸ t.property⟩ K := by
  have he : PriceEquation d.a d.T R := by rw [ha,ht]; exact W.scalar
  have h := H.unique_prices S.scalar he
    (S.initial_projection.trans (h₀.trans W.initial_projection.symm)) t.property
  rw [S.call_price,W.call_price,h]

end Solution

end
end LSV.Calibration.V5
