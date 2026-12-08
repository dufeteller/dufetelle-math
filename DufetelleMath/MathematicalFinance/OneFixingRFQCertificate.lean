import DufetelleMath.MathematicalFinance.OneFixingHedgeCertificate
import DufetelleMath.MathematicalFinance.RationalWitnessScale

/-! Project physically valid witness pairs onto competing sets of put requests. -/

open Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization DufetelleMath.Probability MarketInformation

namespace RationalOneFixingMarket

variable {K J I₁ I₂ U V W : Type*} [Fintype K] [Fintype J] [DecidableEq J]
  [Fintype I₁] [Fintype I₂] [Fintype U] [Fintype V] [Fintype W]

/-- The worst real price diameter after the requests selected in a finite put catalogue. -/
noncomputable def requestDiameter (market : RationalOneFixingMarket K)
    (book : RationalTerminalPayoff U V W) (queries : Finset J) (strike width : J → ℚ) : ℝ :=
  worstDiameter (queries : Set J) (fun j => (width j : ℝ))
    (market.toReal.newPutValues (fun j => (strike j : ℝ))) (fun μ => market.toReal.price μ book.value)

/-- The lower bound accessible from a pair of finite physical laws on a request set. -/
def witnessLower (book : RationalTerminalPayoff U V W) (queries : Finset J) (strike width : J → ℚ)
    (p : RationalAtomicLaw I₁) (q : RationalAtomicLaw I₂) : ℚ :=
  witnessScale queries width (fun j => |p.expectation (putRat (strike j)) - q.expectation (putRat (strike j))|) *
    |p.expectation book.valueRat - q.expectation book.valueRat|

omit [Fintype J] [DecidableEq J] in
/-- The rationally projected witness gives a genuine lower bound for each competitor. -/
theorem witnessLower_sound (market : RationalOneFixingMarket K)
    (book : RationalTerminalPayoff U V W) (queries : Finset J) (strike width : J → ℚ)
    (hwidth : ∀ j ∈ queries, 0 ≤ width j)
    (p : RationalAtomicLaw I₁) (q : RationalAtomicLaw I₂)
    (hp : market.verifyLaw p = true) (hq : market.verifyLaw q = true) :
    (witnessLower book queries strike width p q : ℝ) ≤ market.requestDiameter book queries strike width := by
  have h := oneFixing_witness_bound market.toReal queries (fun j => (strike j : ℝ))
    (fun j => (width j : ℝ)) (fun j hj => Rat.cast_nonneg.mpr (hwidth j hj))
    book.value book.measurable_value book.abs_value_le (market.lawOfAccepted p hp) (market.lawOfAccepted q hq)
  have h1 (j : J) : market.toReal.putPrice (market.lawOfAccepted p hp) (strike j : ℝ) =
      (p.expectation (putRat (strike j)) : ℝ) :=
    market.lawOfAccepted_price p hp _ _ fun k => (cast_putRat _ k).symm
  have h2 (j : J) : market.toReal.putPrice (market.lawOfAccepted q hq) (strike j : ℝ) =
      (q.expectation (putRat (strike j)) : ℝ) :=
    market.lawOfAccepted_price q hq _ _ fun k => (cast_putRat _ k).symm
  have h3 := market.lawOfAccepted_price p hp book.value book.valueRat (fun x => (book.cast_valueRat x).symm)
  have h4 := market.lawOfAccepted_price q hq book.value book.valueRat (fun x => (book.cast_valueRat x).symm)
  change _ ≤ market.requestDiameter book queries strike width at h
  simp_rw [h1, h2, h3, h4] at h
  simpa only [witnessLower, requestDiameter, OneFixingMarket.newPutValues, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_abs, cast_witnessScale] using h

end RationalOneFixingMarket

/-- The two portfolios bounding the difference between two admissible models. -/
structure TerminalDiameterHedge (K J : Type*) where
  upper : TerminalPutHedge K J
  lower : TerminalPutHedge K J

namespace TerminalDiameterHedge

variable {I K J U V W : Type*} [Fintype I] [Fintype K] [Fintype J]
  [Fintype U] [Fintype V] [Fintype W] [DecidableEq J]
  (certificate : TerminalDiameterHedge K J) (market : RationalOneFixingMarket K)

/-- Exact ex ante ask–bid bound for the nominated queries. -/
def bound (width : J → ℚ) : ℚ :=
  certificate.upper.cost market + certificate.lower.cost market +
    ∑ j, |certificate.upper.query j| * width j

/-- Static feasibility, both signed dominations, opposite conditional positions,
and zero exposure to any signal not queried. -/
def verify (book : RationalTerminalPayoff U V W) (queries : Finset J) (strike : J → ℚ)
    (cells : I → HalfOpenCell ℚ) : Bool :=
  certificate.upper.verifyCost market && certificate.lower.verifyCost market &&
    certificate.upper.verifyDomination market strike book 1 cells &&
    certificate.lower.verifyDomination market strike book (-1) cells &&
    decide (∀ j, certificate.lower.query j = -certificate.upper.query j ∧
      (j ∉ queries → certificate.upper.query j = 0))

/-- Accepted portfolios bound the physical worst diameter prior to the reply. -/
theorem verify_sound (book : RationalTerminalPayoff U V W) (queries : Finset J) (strike width : J → ℚ)
    (hwidth : ∀ j ∈ queries, 0 ≤ width j) (cells : I → HalfOpenCell ℚ) (P : HalfOpenPartition I)
    (hP : P.cell = (fun i => (cells i).toReal)) (seed : market.toReal.Law)
    (h : certificate.verify market book queries strike cells = true) :
    market.requestDiameter book queries strike width ≤ (certificate.bound market width : ℝ) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold RationalOneFixingMarket.requestDiameter worstDiameter
  apply csSup_le
  · exact ⟨0, seed, seed, fun i hi => by
      rw [sub_self, abs_zero]
      exact (Rat.cast_nonneg (K := ℝ)).mpr (hwidth i hi), sub_self _⟩
  · rintro _ ⟨p, q, hg, rfl⟩
    have hp := certificate.upper.price_le market strike book 1 cells P hP h.1.1.2 h.1.1.1.1 p
    have hq := certificate.lower.price_le market strike book (-1) cells P hP h.1.2 h.1.1.1.2 q
    have he (j : J) : (certificate.lower.query j : ℝ) = -(certificate.upper.query j : ℝ) := by
      rw [(h.2 j).1, Rat.cast_neg]
    have hdiff : dot (fun j => (certificate.upper.query j : ℝ)) (market.toReal.newPutValues (fun j => (strike j : ℝ)) p) +
        dot (fun j => (certificate.lower.query j : ℝ)) (market.toReal.newPutValues (fun j => (strike j : ℝ)) q) ≤
        ∑ j, |(certificate.upper.query j : ℝ)| * (width j : ℝ) := by
      simp only [dot, he, neg_mul, ← Finset.sum_add_distrib, ← mul_neg, ← mul_add, ← sub_eq_add_neg]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ∈ queries
      · exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg j hj) (abs_nonneg _))
      · simp [(h.2 j).2 hj]
    simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
    simp only [bound, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs]
    linarith

end TerminalDiameterHedge

end DufetelleMath.MathematicalFinance
