import DufetelleMath.MathematicalFinance.OneFixingRFQRanking
import Foundations.MeasureTheory.RationalCutGrid
import Mathlib.Data.Fin.VecNotation

/-! Kernel-evaluated checks for one-fixing RFQ certificates. -/

namespace DufetelleMath.Examples.RFQChecks

open MathematicalFinance Probability DufetelleMath.MeasureTheory

private def grid : RationalCutGrid 1 := ⟨![0, 1], by decide +kernel, by decide +kernel⟩

private def market : RationalOneFixingMarket Empty := ⟨1, Empty.elim, Empty.elim⟩

private def atomBook : RationalTerminalPayoff Empty Empty Unit where
  cash := 0
  putStrike := Empty.elim
  putWeight := Empty.elim
  digitalStrike := Empty.elim
  digitalWeight := Empty.elim
  atomTarget _ := 1
  atomWeight _ := 1

private def cashHedge (a : ℚ) : TerminalPutHedge Empty Unit := ⟨a, 0, Empty.elim, fun _ => 0⟩

private def noQueries : Finset Unit := ∅

private def strike (_ : Unit) : ℚ := 1

private def pair : TerminalDiameterHedge Empty Unit := ⟨cashHedge 1, cashHedge 0⟩

private def falsePair : TerminalDiameterHedge Empty Unit := ⟨cashHedge 0, cashHedge 0⟩

example : pair.verify market atomBook noQueries strike grid.cell = true := by decide +kernel

/-- The hedge cannot ignore the value at the knot, even when both open pieces vanish. -/
example : falsePair.verify market atomBook noQueries strike grid.cell = false := by decide +kernel

private def physical (nodes masses : Fin 2 → ℚ) (h : IsRationalLaw masses) :
    RationalAtomicLaw (Fin 2) := ⟨nodes, masses, h⟩

private def high : RationalAtomicLaw (Fin 2) := physical ![1, 1] ![1, 0] (by constructor <;> decide +kernel)
private def low : RationalAtomicLaw (Fin 2) := physical ![0, 2] ![1/2, 1/2] (by constructor <;> decide +kernel)

private def pool : TerminalWitnessPool Unit (Fin 2) := ⟨fun _ => high, fun _ => low⟩
private def cache (_ : Unit) : TerminalWitnessGap Unit := ⟨1, fun _ => 1 / 2⟩
private def tampered (_ : Unit) : TerminalWitnessGap Unit := ⟨1, fun _ => 1 / 3⟩

example : pool.verify market = true := by decide +kernel
example : pool.verifyGaps atomBook strike cache = true := by decide +kernel
example : pool.verifyGaps atomBook strike tampered = false := by decide +kernel
example : TerminalWitnessPool.verifyRegret cache (fun _ => ()) 1 (fun _ => 1 / 4) 1 (1 / 2) = true := by
  decide +kernel
example : TerminalWitnessPool.verifyRegret cache (fun _ => ()) 1 (fun _ => 1 / 4) 1 (1 / 3) = false := by
  decide +kernel

end DufetelleMath.Examples.RFQChecks
