import DufetelleMath.MathematicalFinance.RationalTwoTimeMarket
import Mathlib.Data.Fin.VecNotation

/-!
# Dependence at fixed marginals in V13, §56.2

The two reported perturbations of the conditional rows keep the initial
and terminal marginal measures unchanged. They give different prices for
the strict/weak two-fixing digital with the contractual sides at one.
-/

namespace DufetelleMath.Examples.V13Dependence

open DufetelleMath.Probability DufetelleMath.MathematicalFinance MeasureTheory

private def tree (firstRow secondRow : Fin 3 → ℚ) : RationalTwoTimeLaw (Fin 2) (Fin 3) where
  initial := ![4 / 5, 6 / 5]
  terminal := ![3 / 5, 1, 7 / 5]
  mass ω := (if ω.1 = 0 then firstRow ω.2 else secondRow ω.2) / 2

def left : RationalTwoTimeLaw (Fin 2) (Fin 3) :=
  tree ![3 / 5, 3 / 10, 1 / 10] ![0, 1 / 2, 1 / 2]

def right : RationalTwoTimeLaw (Fin 2) (Fin 3) :=
  tree ![1 / 2, 1 / 2, 0] ![1 / 10, 3 / 10, 3 / 5]

def digital (x y : ℚ) : ℚ := if x < 1 ∧ 1 ≤ y then 1 else 0

theorem left_accepts : left.verify = true := by decide +kernel
theorem right_accepts : right.verify = true := by decide +kernel

theorem common_marginals_accept : left.verifyCommonMarginals right = true := by decide +kernel

theorem left_price : RationalTwoTimeMarket.price left digital = 1 / 5 := by decide +kernel

theorem right_price : RationalTwoTimeMarket.price right digital = 1 / 4 := by decide +kernel

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

private theorem left_valid : left.IsMartingale := (left.verify_eq_true).mp left_accepts
private theorem right_valid : right.IsMartingale := (right.verify_eq_true).mp right_accepts

/-- Both examples are actual two-time martingales under their own probability measures. -/
theorem martingales :
    Martingale left.process RationalTwoTimeLaw.filtration left_valid.1.toMeasure ∧
    Martingale right.process RationalTwoTimeLaw.filtration right_valid.1.toMeasure :=
  ⟨RationalTwoTimeLaw.martingale left_valid, RationalTwoTimeLaw.martingale right_valid⟩

theorem equal_physical_marginals :
    left_valid.1.toMeasure.map (fun ω : Fin 2 × Fin 3 => (left.initial ω.1 : ℝ)) =
      right_valid.1.toMeasure.map (fun ω : Fin 2 × Fin 3 => (right.initial ω.1 : ℝ)) ∧
    left_valid.1.toMeasure.map (fun ω : Fin 2 × Fin 3 => (left.terminal ω.2 : ℝ)) =
      right_valid.1.toMeasure.map (fun ω : Fin 2 × Fin 3 => (right.terminal ω.2 : ℝ)) :=
  RationalTwoTimeLaw.marginal_measures_eq_of_common left_valid.1 right_valid.1
    ((left.verifyCommonMarginals_eq_true right).mp common_marginals_accept)

theorem digital_price_gap :
    (∫ ω : Fin 2 × Fin 3, (digital (right.initial ω.1) (right.terminal ω.2) : ℝ)
      ∂right_valid.1.toMeasure) -
    (∫ ω : Fin 2 × Fin 3, (digital (left.initial ω.1) (left.terminal ω.2) : ℝ)
      ∂left_valid.1.toMeasure) = 1 / 20 := by
  rw [RationalTwoTimeMarket.integral_eq_price right_valid digital,
    RationalTwoTimeMarket.integral_eq_price left_valid digital, right_price, left_price]
  norm_num

end DufetelleMath.Examples.V13Dependence
