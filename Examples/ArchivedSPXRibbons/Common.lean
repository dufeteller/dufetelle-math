import Examples.ArchivedSPXDual.PhysicalWitness
import Foundations.Optimization.ConvexEnvelopeTable
import DufetelleMath.MathematicalFinance.ThresholdPayoffIntegral

/-! Physical autocall differences affine in their coupon and their convex value. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Coupon

open MathematicalFinance Optimization ConvexEnvelope Probability

/-- The coupon exposure per unit of rate, including the first-date survival condition. -/
def exposure (first last : Fixing) : ThresholdPayoff :=
  .initialAtLeast (4400 / first.forward)
    (.terminalAtLeast (3960 / last.forward) (.affine 0 0) (.affine last.discount 0)) (.affine 0 0)

/-- The original autocall with an arbitrary rational coupon. -/
def contract (first last : Fixing) (coupon : ℚ) : ThresholdPayoff :=
  .initialAtLeast (4400 / first.forward)
    (.terminalAtLeast (3960 / last.forward)
      (.affine 0 (last.discount * last.forward / 4400)) (.affine ((1 + coupon) * last.discount) 0))
    (.affine ((26 / 25) * first.discount) 0)

theorem contract_value (first last : Fixing) (r : ℚ) (x y : ℝ) :
    (contract first last r).value x y = (contract first last 0).value x y +
      (r : ℝ) * (exposure first last).value x y := by
  by_cases hx : (4400 : ℝ) / (first.forward : ℝ) ≤ x <;>
    by_cases hy : (3960 : ℝ) / (last.forward : ℝ) ≤ y <;>
    simp [contract, exposure, ThresholdPayoff.value, hx, hy]
  all_goals ring

/-- Expected value of a specified physical law is affine in the coupon. -/
theorem price_affine {first last : Fixing} {Ω : Type*} [MeasurableSpace Ω]
    (μ : FixingLaw first last Ω) (r : ℚ) :
    μ.price (contract first last r) = μ.price (contract first last 0) + (r : ℝ) * μ.price (exposure first last) := by
  let _ : IsProbabilityMeasure μ.law := μ.probability
  have hbase := ThresholdPayoff.integrable_value μ.initial_measurable μ.terminal_measurable
    μ.terminal_integrable (contract first last 0)
  have he := ThresholdPayoff.integrable_value μ.initial_measurable μ.terminal_measurable
    μ.terminal_integrable (exposure first last)
  unfold FixingLaw.price
  calc
    (∫ ω, (contract first last r).value (μ.initial ω) (μ.terminal ω) ∂μ.law) =
        ∫ ω, (contract first last 0).value (μ.initial ω) (μ.terminal ω) +
          (r : ℝ) * (exposure first last).value (μ.initial ω) (μ.terminal ω) ∂μ.law :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        contract_value first last r (μ.initial ω) (μ.terminal ω))
    _ = _ := by rw [integral_add hbase (he.const_mul (r : ℝ)), integral_const_mul]

/-- Two physical martingale laws with the same pair of marginal measures. -/
structure Pair (first last : Fixing) where
  Ω : Type
  measurableSpace : MeasurableSpace Ω
  high : @FixingLaw first last Ω measurableSpace
  low : @FixingLaw first last Ω measurableSpace
  same : high.SameMarginals low

/-- The affine price difference contributed by a fixed pair. -/
noncomputable def Pair.line {first last : Fixing} (p : Pair first last) : AffineLine ℝ :=
  let _ : MeasurableSpace p.Ω := p.measurableSpace
  ⟨p.high.price (exposure first last) - p.low.price (exposure first last),
    p.high.price (contract first last 0) - p.low.price (contract first last 0)⟩

@[simp] theorem Pair.line_at_rat {first last : Fixing} (p : Pair first last) (r : ℚ) :
    p.line.eval (r : ℝ) =
      @FixingLaw.price first last p.Ω p.measurableSpace p.high (contract first last r) -
      @FixingLaw.price first last p.Ω p.measurableSpace p.low (contract first last r) := by
  let _ : MeasurableSpace p.Ω := p.measurableSpace
  rw [price_affine p.high, price_affine p.low]
  simp only [Pair.line, AffineLine.eval]
  ring

/-- Worst common-marginal difference for the selected normalized SPX market. -/
noncomputable def value (first last : Fixing) (r : ℝ) : ℝ := familyValue (@Pair.line first last) r

theorem node_upper {first last : Fixing} {n m : ℕ}
    (P : DufetelleMath.MeasureTheory.RationalCutGrid n) (Q : DufetelleMath.MeasureTheory.RationalCutGrid m)
    (r : ℚ) (bound : ℚ)
    (hput1 : ∀ (i : Fin 11) j, (P.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true)
    (hput2 : ∀ (i : Fin 11) j, (Q.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true)
    (hp : ∀ h : Bool, (if h then (contract first last r).scale (-1) else contract first last r).verifyPieces P.cell Q.cell = true)
    {certificate : UpperCertificate (TransportRows Unit Bool (Fin (n + 1)) (Fin (m + 1)) Quote Empty) ℚ}
    (hcert : (outerMarket first last P.cell Q.cell (fun (_ : Bool) => ())
      (fun h => if h then (contract first last r).scale (-1) else contract first last r)).verifyTransportUpper
      certificate bound = true) :
    ∀ p : Pair first last, p.line.eval (r : ℝ) ≤ (bound : ℝ) := by
  intro p
  let _ : MeasurableSpace p.Ω := p.measurableSpace
  let laws := fun h : Bool => if h then p.low else p.high
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl p.high
    · exact p.same.symm
  have hb := outerMarket_bounds_laws first last P Q (fun (_ : Bool) => ())
    (fun h => if h then (contract first last r).scale (-1) else contract first last r) (fun _ => false)
    laws h hput1 hput2 hp hcert
  rw [Pair.line_at_rat]
  simpa [laws, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hb

/-- A table with accepted inner witnesses and all its exterior nodes bounds the
physical price difference uniformly, including the endpoints of the coupon range. -/
theorem ribbon_sound {first last : Fixing} [Nonempty (Pair first last)] {n : ℕ}
    (T : Table n) (tol : ℚ) (h : T.verifyWidth tol = true)
    (hupper : ∀ i (p : Pair first last), p.line.eval (T.grid.cut i : ℝ) ≤ (T.upper i : ℝ))
    (hlower : ∀ i, ∃ p : Pair first last, (T.lower i).toReal = p.line)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ)) :
    ∃ i, let s := T.segment i
      t ∈ Icc (s.left : ℝ) (s.right : ℝ) ∧
      |value first last t - (s.upper.toReal.eval t +
        max (s.lowerLeft.toReal.eval t) (s.lowerRight.toReal.eval t)) / 2| ≤ (tol : ℝ) / 2 := by
  have hr : 0 < (T.grid.cut (Fin.last (n + 1)) : ℝ) := by
    have hidx : (0 : Fin (n + 2)) < Fin.last (n + 1) := by
      change 0 < n + 1
      omega
    have hl := T.grid.increasing hidx
    rw [T.grid.zero] at hl
    exact Rat.cast_pos.mpr hl
  have hleft (p : Pair first last) : p.line.eval 0 ≤ (T.upper 0 : ℝ) := by
    simpa [T.grid.zero] using hupper 0 p
  have hB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ)) :
      BddAbove (range fun p : Pair first last => p.line.eval s) := by
    refine ⟨secant 0 (T.grid.cut (Fin.last (n + 1))) (T.upper 0) (T.upper (Fin.last (n + 1))) s, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact bound_family_between Pair.line hr hs hleft (hupper (Fin.last (n + 1))) p
  have hV : ConvexOn ℝ (Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ)) (value first last) :=
    familyValue_convex Pair.line (convex_Icc _ _) hB
  apply T.verifyWidth_sound tol h hV _ _ ht
  · intro j
    apply csSup_le (range_nonempty _)
    rintro _ ⟨p, rfl⟩
    exact hupper j p
  · intro j s hs
    obtain ⟨p, hp⟩ := hlower j
    rw [hp]
    exact le_csSup (hB s hs) (mem_range_self p)

section Witness

variable {first last : Fixing} {I P T : Type} [Fintype I] [DecidableEq I] [Fintype P]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace P] [MeasurableSingletonClass P]
  [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]

/-- Put matching finite path trees into the physical pair class. -/
noncomputable def Pair.ofTrees (high low : RationalPathTree I P)
    (hh : high.verifyNormalizedMarket (market first last) = true)
    (hl : low.verifyNormalizedMarket (market first last) = true)
    (terminal : T → ℚ) (labelHigh labelLow : P → T)
    (hc : high.verifyCommonMarginals low terminal labelHigh labelLow = true) : Pair first last where
  Ω := I × P
  measurableSpace := inferInstance
  high := FixingLaw.ofPathTree high hh
  low := FixingLaw.ofPathTree low hl
  same := high.verifyCommonMarginals_sound low (high.verify_of_verifyNormalizedMarket hh)
    (low.verify_of_verifyNormalizedMarket hl) hc

omit [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T] in
private theorem tree_price (tree : RationalPathTree I P)
    (h : tree.verifyNormalizedMarket (market first last) = true) (payout : ThresholdPayoff) :
    (FixingLaw.ofPathTree tree h).price payout = (tree.price payout.valueRat : ℝ) := by
  let ht := tree.admissible_of_verifyNormalizedMarket h
  change (∫ ip : I × P, payout.value (tree.initial ip.1 : ℝ) (tree.terminal ip.2 : ℝ) ∂ht.1.1.toMeasure) = _
  simp_rw [← ThresholdPayoff.cast_valueRat]
  exact (RationalTwoTimeMarket.integral_eq_price ht.1 payout.valueRat).trans
    (congrArg (fun q : ℚ => (q : ℝ)) (tree.price_toTree payout.valueRat))

/-- The achieved objective and its slope fix the entire affine witness. -/
theorem Pair.ofTrees_line (high low : RationalPathTree I P)
    (hh : high.verifyNormalizedMarket (market first last) = true)
    (hl : low.verifyNormalizedMarket (market first last) = true)
    (terminal : T → ℚ) (labelHigh labelLow : P → T)
    (hc : high.verifyCommonMarginals low terminal labelHigh labelLow = true)
    (r value slope : ℚ)
    (hv : high.price (contract first last r).valueRat - low.price (contract first last r).valueRat = value)
    (hs : high.price (exposure first last).valueRat - low.price (exposure first last).valueRat = slope) :
    (⟨slope, value - r * slope⟩ : AffineLine ℚ).toReal = (Pair.ofTrees high low hh hl terminal labelHigh labelLow hc).line := by
  let p := Pair.ofTrees high low hh hl terminal labelHigh labelLow hc
  have hline : p.line.eval (r : ℝ) = (value : ℝ) := by
    rw [Pair.line_at_rat]
    change (FixingLaw.ofPathTree high hh).price _ - (FixingLaw.ofPathTree low hl).price _ = _
    rw [tree_price high hh, tree_price low hl, ← Rat.cast_sub, hv]
  have hslope : p.line.slope = (slope : ℝ) := by
    change (FixingLaw.ofPathTree high hh).price _ - (FixingLaw.ofPathTree low hl).price _ = _
    rw [tree_price high hh, tree_price low hl, ← Rat.cast_sub, hs]
  have hconst : p.line.intercept = (value : ℝ) - (r : ℝ) * (slope : ℝ) := by
    unfold AffineLine.eval at hline
    rw [hslope] at hline
    linarith
  change _ = p.line
  cases h : p.line with
  | mk a b =>
    rw [h] at hslope hconst
    simp only [AffineLine.toReal, Rat.cast_sub, Rat.cast_mul]
    change a = (slope : ℝ) at hslope
    change b = (value : ℝ) - (r : ℝ) * (slope : ℝ) at hconst
    rw [← hslope] at hconst ⊢
    rw [← hconst]

end Witness

end DufetelleMath.Examples.ArchivedSPXPrimal.Coupon
