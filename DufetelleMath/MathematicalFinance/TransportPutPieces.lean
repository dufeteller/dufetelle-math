import DufetelleMath.MathematicalFinance.ThresholdPayoff
import DufetelleMath.MathematicalFinance.SemiStaticHedge

/-! Exact affine coefficients and physical compatibility for market put rows. -/

namespace DufetelleMath.MathematicalFinance.MarginalPieces

open DufetelleMath.MeasureTheory TwoTimeCellMoments

private def putAffine (k lower : ℚ) : ℚ × ℚ :=
  if k ≤ lower then (0, 0) else (k, -1)

private theorem put_eq_of_verify {cell : HalfOpenCell ℚ} {k : ℚ} {x : ℝ}
    (h : cell.verifyThreshold k = true) (hx : x ∈ cell.toReal) :
    putPayoff (k : ℝ) x = ((putAffine k cell.lower).1 : ℝ) + ((putAffine k cell.lower).2 : ℝ) * x := by
  have hc := HalfOpenCell.threshold_of_verifyThreshold h hx
  by_cases hk : k ≤ cell.lower
  · have hh : (k : ℝ) ≤ x := hc.mpr hk
    simp [putPayoff, putAffine, hk, max_eq_right (sub_nonpos.mpr hh)]
  · have hh : x ≤ (k : ℝ) := (lt_of_not_ge fun hx => hk (hc.mp hx)).le
    simp [putPayoff, putAffine, hk, sub_eq_add_neg, hh]

variable {I J : Type*}

/-- Put on the first fixing, with separate affine coefficients on each initial cell. -/
def firstPut (first : I → HalfOpenCell ℚ) (k : ℚ) : MarginalPieces ℚ I J where
  firstConstant i := (putAffine k (first i).lower).1
  firstSlope i := (putAffine k (first i).lower).2
  lastConstant _ := 0
  lastSlope _ := 0

/-- Put on the second fixing, with separate affine coefficients on each terminal cell. -/
def lastPut (last : J → HalfOpenCell ℚ) (k : ℚ) : MarginalPieces ℚ I J where
  firstConstant _ := 0
  firstSlope _ := 0
  lastConstant j := (putAffine k (last j).lower).1
  lastSlope j := (putAffine k (last j).lower).2

theorem compatible_firstPut (first : I → HalfOpenCell ℚ) (k : ℚ)
    (P : HalfOpenPartition I) (Q : HalfOpenPartition J)
    (hp : P.cell = (fun i => (first i).toReal))
    (h : ∀ i, (first i).verifyThreshold k = true) :
    TransportProgram.Compatible P Q (firstPut (J := J) first k).toReal.toPayoff
      (fun x _ => putPayoff (k : ℝ) x) := by
  intro i j x y hx _
  rw [hp] at hx
  simpa [firstPut, toReal, toPayoff] using put_eq_of_verify (h i) hx

theorem compatible_lastPut (last : J → HalfOpenCell ℚ) (k : ℚ)
    (P : HalfOpenPartition I) (Q : HalfOpenPartition J)
    (hq : Q.cell = (fun j => (last j).toReal))
    (h : ∀ j, (last j).verifyThreshold k = true) :
    TransportProgram.Compatible P Q (lastPut (I := I) last k).toReal.toPayoff
      (fun _ y => putPayoff (k : ℝ) y) := by
  intro i j x y _ hy
  rw [hq] at hy
  simpa [lastPut, toReal, toPayoff] using put_eq_of_verify (h j) hy

end DufetelleMath.MathematicalFinance.MarginalPieces
