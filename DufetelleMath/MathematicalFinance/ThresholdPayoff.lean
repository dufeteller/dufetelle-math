import DufetelleMath.MathematicalFinance.TransportPhysicalBound

/-! Exact affine pieces for contracts with finitely many inclusive fixing thresholds. -/

namespace DufetelleMath.MeasureTheory.HalfOpenCell

/-- Decide from the endpoints whether the cell lies wholly on one side of the threshold. -/
def verifyThreshold (cell : HalfOpenCell ℚ) (k : ℚ) : Bool :=
  decide (k ≤ cell.lower) || (cell.upper.map fun u => decide (u ≤ k)).getD false

theorem threshold_of_verifyThreshold {cell : HalfOpenCell ℚ} {k : ℚ} {x : ℝ}
    (h : cell.verifyThreshold k = true) (hx : x ∈ cell.toReal) :
    (k : ℝ) ≤ x ↔ k ≤ cell.lower := by
  refine ⟨?_, fun hk => (Rat.cast_le.mpr hk).trans hx.1⟩
  intro hk
  by_contra hn
  have hh := (Bool.or_eq_true_iff.mp h).resolve_left (by simp [hn])
  cases hu : cell.upper with
  | none => simp [hu] at hh
  | some u =>
    have huk : (u : ℝ) ≤ (k : ℝ) := Rat.cast_le.mpr (by simpa [hu] using hh)
    have hxu : x < (u : ℝ) := hx.2 _ (by simp [toReal, hu])
    exact (not_le_of_gt hxu) (huk.trans hk)

end DufetelleMath.MeasureTheory.HalfOpenCell

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory TwoTimeCellMoments

/-- A contract whose terminal payoff is affine once its inclusive fixing thresholds
are resolved. This includes constants, digitals and capped linear payment branches. -/
inductive ThresholdPayoff where
  | affine (constant terminalSlope : ℚ)
  | initialAtLeast (strike : ℚ) (below atOrAbove : ThresholdPayoff)
  | terminalAtLeast (strike : ℚ) (below atOrAbove : ThresholdPayoff)

namespace ThresholdPayoff

/-- Interpret the source contract on physical real values. -/
noncomputable def value : ThresholdPayoff → ℝ → ℝ → ℝ
  | .affine c m, _, y => (c : ℝ) + (m : ℝ) * y
  | .initialAtLeast k lo hi, x, y => if (k : ℝ) ≤ x then hi.value x y else lo.value x y
  | .terminalAtLeast k lo hi, x, y => if (k : ℝ) ≤ y then hi.value x y else lo.value x y

/-- Evaluate the same contract with rational arithmetic. -/
def valueRat : ThresholdPayoff → ℚ → ℚ → ℚ
  | .affine c m, _, y => c + m * y
  | .initialAtLeast k lo hi, x, y => if k ≤ x then hi.valueRat x y else lo.valueRat x y
  | .terminalAtLeast k lo hi, x, y => if k ≤ y then hi.valueRat x y else lo.valueRat x y

theorem cast_valueRat (p : ThresholdPayoff) (x y : ℚ) :
    (p.valueRat x y : ℝ) = p.value (x : ℝ) (y : ℝ) := by
  induction p with
  | affine => simp [valueRat, value]
  | initialAtLeast k lo hi hlo hhi =>
    by_cases h : k ≤ x <;> simp [valueRat, value, h, hlo, hhi]
  | terminalAtLeast k lo hi hlo hhi =>
    by_cases h : k ≤ y <;> simp [valueRat, value, h, hlo, hhi]

/-- Multiply every branch by the same signed factor. -/
def scale (s : ℚ) : ThresholdPayoff → ThresholdPayoff
  | .affine c m => .affine (s * c) (s * m)
  | .initialAtLeast k lo hi => .initialAtLeast k (scale s lo) (scale s hi)
  | .terminalAtLeast k lo hi => .terminalAtLeast k (scale s lo) (scale s hi)

theorem value_scale (s : ℚ) (p : ThresholdPayoff) (x y : ℝ) :
    (p.scale s).value x y = (s : ℝ) * p.value x y := by
  induction p with
  | affine => simp [scale, value, mul_add, mul_assoc]
  | initialAtLeast k lo hi hlo hhi =>
    by_cases h : (k : ℝ) ≤ x <;> simp [scale, value, h, hlo, hhi]
  | terminalAtLeast k lo hi hlo hhi =>
    by_cases h : (k : ℝ) ≤ y <;> simp [scale, value, h, hlo, hhi]

/-- Verify that all relevant threshold branches are constant on the cell rectangle. -/
def verify : ThresholdPayoff → HalfOpenCell ℚ → HalfOpenCell ℚ → Bool
  | .affine _ _, _, _ => true
  | .initialAtLeast k lo hi, x, y => x.verifyThreshold k &&
    (if k ≤ x.lower then hi.verify x y else lo.verify x y)
  | .terminalAtLeast k lo hi, x, y => y.verifyThreshold k &&
    (if k ≤ y.lower then hi.verify x y else lo.verify x y)

/-- Choose the affine branch using the physical left endpoint of each cell. -/
def coefficients : ThresholdPayoff → ℚ → ℚ → ℚ × ℚ
  | .affine c m, _, _ => (c, m)
  | .initialAtLeast k lo hi, x, y => if k ≤ x then hi.coefficients x y else lo.coefficients x y
  | .terminalAtLeast k lo hi, x, y => if k ≤ y then hi.coefficients x y else lo.coefficients x y

theorem value_eq_of_verify (p : ThresholdPayoff) {i j : HalfOpenCell ℚ} {x y : ℝ}
    (h : p.verify i j = true) (hx : x ∈ i.toReal) (hy : y ∈ j.toReal) :
    p.value x y = ((p.coefficients i.lower j.lower).1 : ℝ) +
      ((p.coefficients i.lower j.lower).2 : ℝ) * y := by
  induction p with
  | affine => rfl
  | initialAtLeast k lo hi hlo hhi =>
    obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
    have hc := HalfOpenCell.threshold_of_verifyThreshold hk hx
    by_cases hcut : k ≤ i.lower
    · have hchild : hi.verify i j = true := by simpa [hcut] using h
      simpa [value, coefficients, hcut, hc.mpr hcut] using hhi hchild
    · have hn : ¬ (k : ℝ) ≤ x := fun he => hcut (hc.mp he)
      have hchild : lo.verify i j = true := by simpa [hcut] using h
      simpa [value, coefficients, hcut, hn] using hlo hchild
  | terminalAtLeast k lo hi hlo hhi =>
    obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
    have hc := HalfOpenCell.threshold_of_verifyThreshold hk hy
    by_cases hcut : k ≤ j.lower
    · have hchild : hi.verify i j = true := by simpa [hcut] using h
      simpa [value, coefficients, hcut, hc.mpr hcut] using hhi hchild
    · have hn : ¬ (k : ℝ) ≤ y := fun he => hcut (hc.mp he)
      have hchild : lo.verify i j = true := by simpa [hcut] using h
      simpa [value, coefficients, hcut, hn] using hlo hchild

/-- The compiler directly produces the coefficients used by the transport program. -/
def pieces {I J : Type*} (p : ThresholdPayoff) (first : I → HalfOpenCell ℚ)
    (last : J → HalfOpenCell ℚ) : PayoffPieces ℚ I J where
  constant _ := 0
  initialSlope _ := 0
  terminalConstant i j := (p.coefficients (first i).lower (last j).lower).1
  terminalSlope i j := (p.coefficients (first i).lower (last j).lower).2

/-- Check the full rectangle partition against the declared trades. -/
def verifyPieces {I J : Type*} [Fintype I] [Fintype J] (p : ThresholdPayoff)
    (first : I → HalfOpenCell ℚ) (last : J → HalfOpenCell ℚ) : Bool :=
  decide (∀ i j, p.verify (first i) (last j) = true)

theorem compatible_of_verifyPieces {I J : Type*} [Fintype I] [Fintype J]
    (p : ThresholdPayoff) (first : I → HalfOpenCell ℚ) (last : J → HalfOpenCell ℚ)
    (P : HalfOpenPartition I) (Q : HalfOpenPartition J)
    (hp : P.cell = (fun i => (first i).toReal)) (hq : Q.cell = (fun j => (last j).toReal))
    (h : p.verifyPieces first last = true) :
    TransportProgram.Compatible P Q (p.pieces first last).toReal p.value := by
  have ha : ∀ i j, p.verify (first i) (last j) = true := of_decide_eq_true h
  intro i j x y hx hy
  rw [hp] at hx
  rw [hq] at hy
  simpa [pieces, PayoffPieces.toReal] using p.value_eq_of_verify (ha i j) hx hy

end ThresholdPayoff

end DufetelleMath.MathematicalFinance
