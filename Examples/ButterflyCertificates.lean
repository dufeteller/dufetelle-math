import Foundations.Optimization.ButterflyBudget
import DufetelleMath.MathematicalFinance.PutButterfly
import Mathlib.Data.Fin.VecNotation

/-!
# Published one-fixing butterfly examples

The first pair is the V13 §54 diagram at threshold 4340, with actual
probability measures. The second test replays the shared-vertex linear
program of the same section using exact primal and dual arithmetic.
-/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.Examples.ButterflyCertificates

open DufetelleMath.Optimization DufetelleMath.MathematicalFinance

private noncomputable def atomAtThreshold : Measure ℝ := barycentricMeasure 4340 4340 4340
private noncomputable def shiftedLaw : Measure ℝ := barycentricMeasure 4338 4350 4340
private noncomputable def digital (x : ℝ) : ℝ := if 4340 ≤ x then 1 else 0

theorem published_laws_probability_and_mean :
    IsProbabilityMeasure atomAtThreshold ∧ IsProbabilityMeasure shiftedLaw ∧
      (∫ x, x ∂atomAtThreshold) = 4340 ∧ (∫ x, x ∂shiftedLaw) = 4340 := by
  refine ⟨barycentricMeasure_probability (by norm_num) (by norm_num),
    barycentricMeasure_probability (by norm_num) (by norm_num),
    barycentricMeasure_mean (by norm_num) (by norm_num),
    barycentricMeasure_mean (by norm_num) (by norm_num)⟩

/-- All puts at strikes outside the open grid cell agree under the published laws. -/
theorem published_common_put_prices (k : ℝ) (hk : k ≤ 4300 ∨ 4350 ≤ k) :
    (∫ x, putPayoff k x ∂atomAtThreshold) = ∫ x, putPayoff k x ∂shiftedLaw := by
  unfold atomAtThreshold shiftedLaw
  rw [integral_barycentricMeasure (by norm_num : (4340 : ℝ) ≤ 4340) (by norm_num),
    integral_barycentricMeasure (by norm_num : (4338 : ℝ) ≤ 4340) (by norm_num)]
  exact (barycentric_replacement_put (by norm_num) (by norm_num) (by norm_num)
    zero_le_one (by norm_num) (by norm_num) hk).trans
    (barycentric_replacement_put (by norm_num) (by norm_num) (by norm_num)
      zero_le_one (by norm_num) (by norm_num) hk).symm

/-- The diagram's right-inclusive digital prices are one and one sixth. -/
theorem published_digital_prices :
    (∫ x, digital x ∂atomAtThreshold) = 1 ∧ (∫ x, digital x ∂shiftedLaw) = 1 / 6 := by
  unfold atomAtThreshold shiftedLaw
  rw [integral_barycentricMeasure (by norm_num : (4340 : ℝ) ≤ 4340) (by norm_num),
    integral_barycentricMeasure (by norm_num : (4338 : ℝ) ≤ 4340) (by norm_num)]
  norm_num [DufetelleMath.MeasureTheory.lowerAtomMass, DufetelleMath.MeasureTheory.upperAtomMass, digital]

private def sharedMatrix : Fin 3 → Fin 2 → ℚ :=
  ![![1 / 2, 0], ![1 / 2, 1 / 2], ![0, 1 / 2]]

private def capacities : Fin 3 → ℚ := fun _ => 1 / 3

private def rewards : Fin 2 → ℚ := fun _ => 1 / 2

private def allocation : Fin 2 → ℚ := ![2 / 3, 0]

private def resourcePrices : Fin 3 → ℚ := ![0, 1, 0]

theorem shared_optimum_accepted :
    ButterflyBudget.verifyOptimum sharedMatrix capacities rewards allocation resourcePrices = true := by
  decide +kernel

theorem shared_optimum_value : dot rewards allocation = 1 / 3 := by decide +kernel

example : (ButterflyBudget.problem sharedMatrix capacities rewards).verifyFeasible
    (![2 / 3, 2 / 3] : Fin 2 → ℚ) = false := by decide +kernel

example : ButterflyBudget.verifyOptimum sharedMatrix capacities rewards allocation
    (![0, 0, 0] : Fin 3 → ℚ) = false := by decide +kernel

end DufetelleMath.Examples.ButterflyCertificates
