import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum
import Foundations.MeasureTheory.RationalCutGrid
import Mathlib.Data.Fin.VecNotation

/-! Kernel-evaluated checks for the response and signed price verifiers. -/

namespace DufetelleMath.Examples.RFQReplyChecks

open MathematicalFinance Probability DufetelleMath.MeasureTheory

private def grid : RationalCutGrid 1 := ⟨![0, 1], by decide +kernel, by decide +kernel⟩

private def market : RationalOneFixingMarket Empty := ⟨1, Empty.elim, Empty.elim⟩

private def cashBook : RationalTerminalPayoff Empty Empty Empty :=
  ⟨1, Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

private def hedge : TerminalDiameterHedge Empty Unit :=
  ⟨⟨1, 0, Empty.elim, fun _ => 2⟩, ⟨-1, 0, Empty.elim, fun _ => -2⟩⟩

example : hedge.checkReply market (fun _ => 3) (fun _ => 4) 1 = true := by decide +kernel
example : hedge.checkReply market (fun _ => 3) (fun _ => 4) (1 / 2) = false := by decide +kernel

private def atomLaw : RationalAtomicLaw Unit := ⟨fun _ => 1, fun _ => 1, by constructor <;> decide +kernel⟩

private def priceCertificate : TerminalPriceCertificate Empty Unit :=
  ⟨atomLaw, ⟨1, 0, Empty.elim, Empty.elim⟩, 1, 1⟩

example : priceCertificate.verify market cashBook 1 grid.cell = true := by decide +kernel
example : ({ priceCertificate with lower := 0 }).verify market cashBook 1 grid.cell = false := by decide +kernel

end DufetelleMath.Examples.RFQReplyChecks
