import DufetelleMath.MathematicalFinance.OneFixingHedgeCertificate

/-! Simultaneous inner and outer price bounds for a finite set of observed quotes. -/

open Set

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability DufetelleMath.MeasureTheory

/-- A physical witness and a static superhedge for either sign of the payoff. -/
structure TerminalPriceCertificate (K N : Type*) [Fintype N] where
  law : RationalAtomicLaw N
  hedge : TerminalPutHedge K Empty
  lower : ℚ
  upper : ℚ

namespace TerminalPriceCertificate

variable {I K N U V W : Type*} [Fintype I] [Fintype K] [Fintype N]
  [Fintype U] [Fintype V] [Fintype W]
  (certificate : TerminalPriceCertificate K N) (market : RationalOneFixingMarket K)

/-- Verify a bound including the exact price of the supplied physical law. -/
def verify (book : RationalTerminalPayoff U V W) (sign : ℚ) (cells : I → HalfOpenCell ℚ) : Bool :=
  market.verifyLaw certificate.law && certificate.hedge.verifyCost market &&
    certificate.hedge.verifyDomination market Empty.elim book sign cells &&
    decide (sign * certificate.law.expectation book.valueRat = certificate.lower ∧
      certificate.hedge.cost market = certificate.upper)

/-- The lower endpoint is attained by the submitted model, and the upper endpoint
controls the continuum of models realizing the bid–ask data. -/
theorem verify_sound (book : RationalTerminalPayoff U V W) (sign : ℚ) (cells : I → HalfOpenCell ℚ)
    (P : HalfOpenPartition I) (hP : P.cell = (fun i => (cells i).toReal))
    (h : certificate.verify market book sign cells = true) :
    (∃ p : market.toReal.Law, (sign : ℝ) * market.toReal.price p book.value = (certificate.lower : ℝ)) ∧
    ∀ p : market.toReal.Law, (sign : ℝ) * market.toReal.price p book.value ≤ (certificate.upper : ℝ) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  let p := market.lawOfAccepted certificate.law h.1.1.1
  refine ⟨⟨p, ?_⟩, fun q => ?_⟩
  · have he := market.lawOfAccepted_price certificate.law h.1.1.1 book.value book.valueRat
      (fun x => (book.cast_valueRat x).symm)
    change (sign : ℝ) * market.toReal.price p book.value = _
    rw [he, ← Rat.cast_mul, h.2.1]
  · have hq := certificate.hedge.price_le market (Empty.elim : Empty → ℚ) book sign cells P hP h.1.2 h.1.1.2 q
    simpa [Optimization.dot, h.2.2] using hq

end TerminalPriceCertificate

end DufetelleMath.MathematicalFinance
