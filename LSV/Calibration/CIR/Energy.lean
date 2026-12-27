/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Cost

/-!
# The complete optimized energy formula and uniform lower bound (4.5)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (m v : ι → ℝ) {ε : ℝ}

theorem dual_eq_work (h : Interval.corrected (A.raw Q t) ε v = m) :
    A.dual Q t ε m v = (∫ x, A.work (t,v,x) ∂(Q : Measure ℝ)) + ε/2 * ∑ i, (v i)^2 := by
  have he : (∑ i, v i*m i) = (∑ i, v i*A.raw Q t v i) + ε * ∑ i, (v i)^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : A.raw Q t v i + ε * v i = m i := congrFun h i
    rw [← hi]
    ring
  rw [A.total_work,dual,he]
  ring

theorem dual_energy (h : Interval.corrected (A.raw Q t) ε v = m) :
    A.dual Q t ε m v = t.val*A.E Q t v + A.cost Q t v + ε/2 * ∑ i, (v i)^2 := by
  rw [A.dual_eq_work Q t m v h,A.total_split]

theorem dual_lower (h : Interval.corrected (A.raw Q t) ε v = m) {T : ℝ} (ht : t.val ≤ T) :
    A.cost Q t v/2 + ε/2 * (∑ i, (v i)^2) - (∫ y, majorant A.P.ν T y ∂ray) ≤
      A.dual Q t ε m v := by
  rw [A.dual_eq_work Q t m v h]
  linarith only [A.total_lower Q t v ht]

theorem optimized_energy (hε : 0 < ε) {T : ℝ} (ht : t.val ≤ T) :
    let a := A.optimizer Q t m hε
    A.dual Q t ε m a = t.val*A.E Q t a + A.cost Q t a + ε/2 * (∑ i, (a i)^2) ∧
    A.cost Q t a/2 + ε/2 * (∑ i, (a i)^2) - (∫ y, majorant A.P.ν T y ∂ray) ≤
      A.dual Q t ε m a :=
  ⟨A.dual_energy Q t m _ (A.corrected_eq Q t m hε),
    A.dual_lower Q t m _ (A.corrected_eq Q t m hε) ht⟩

end Stage

end
end LSV.Calibration.CIR
