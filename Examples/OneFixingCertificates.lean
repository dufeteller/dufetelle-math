import DufetelleMath.MathematicalFinance.MarketWitnessReuse
import Mathlib.Data.Fin.VecNotation

/-! Exact mixing factors for a pair of one-fixing price witnesses. -/

namespace DufetelleMath.Examples.OneFixingCertificates

open DufetelleMath.MathematicalFinance.MarketInformation

theorem positive_gap_limits_mixture :
    witnessScale (Finset.univ : Finset (Fin 2)) (![0, 1] : Fin 2 → ℚ) ![0, 2] = 1 / 2 := by
  decide +kernel

example : witnessScale (Finset.univ : Finset (Fin 2)) (![0, 0] : Fin 2 → ℚ) ![0, 2] = 0 := by
  decide +kernel

example : witnessScale (∅ : Finset (Fin 2)) (![0, 0] : Fin 2 → ℚ) ![0, 2] = 1 := by
  decide +kernel

end DufetelleMath.Examples.OneFixingCertificates
