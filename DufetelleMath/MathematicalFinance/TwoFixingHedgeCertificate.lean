import DufetelleMath.MathematicalFinance.TransportPutPieces
import Foundations.MeasureTheory.RationalCutGrid
import Foundations.Optimization.AffineDomination

/-! Piecewise semi-static portfolio certificates on the physical price quadrant. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization

/-- The normalized traded put strikes and their signed-cost intervals. -/
structure FixingPutStrip (K : Type*) where
  strike : K → ℚ
  quote : K → Interval ℚ

/-- Original portfolio positions, with one trading position for each first-date cell. -/
structure TwoFixingHedge (I K L : Type*) where
  cash : ℚ
  forward : ℚ
  first : K → ℚ
  last : L → ℚ
  delta : I → ℚ

namespace TwoFixingHedge

variable {I J K L : Type*} [Fintype K] [Fintype L]

private def putLine (k lower : ℚ) : AffineLine ℚ :=
  if k ≤ lower then ⟨0, 0⟩ else ⟨-1, k⟩

private theorem putLine_sound {cell : HalfOpenCell ℚ} {k : ℚ} (h : cell.verifyThreshold k = true)
    {x : ℝ} (hx : x ∈ cell.toReal) : (putLine k cell.lower).toReal.eval x = putPayoff (k : ℝ) x := by
  have he := HalfOpenCell.threshold_of_verifyThreshold h hx
  by_cases hk : k ≤ cell.lower
  · have hh : (k : ℝ) ≤ x := he.mpr hk
    simp [putLine, hk, AffineLine.toReal, AffineLine.eval, putPayoff, max_eq_right (sub_nonpos.mpr hh)]
  · have hh : x ≤ (k : ℝ) := (lt_of_not_ge fun hx => hk (he.mp hx)).le
    rw [putPayoff, max_eq_left (sub_nonneg.mpr hh)]
    simp [putLine, hk, AffineLine.toReal, AffineLine.eval, sub_eq_add_neg, add_comm]

/-- Cash, forward, early puts and the initial side of the trading gain. -/
def earlyLine (hedge : TwoFixingHedge I K L) (first : FixingPutStrip K)
    (P : I → HalfOpenCell ℚ) (i : I) : AffineLine ℚ where
  slope := hedge.forward - hedge.delta i + ∑ k, hedge.first k * (putLine (first.strike k) (P i).lower).slope
  intercept := hedge.cash + ∑ k, hedge.first k * (putLine (first.strike k) (P i).lower).intercept

/-- Terminal puts and the terminal side of the gain, less the target contract. -/
def lateLine (hedge : TwoFixingHedge I K L) (last : FixingPutStrip L) (payout : ThresholdPayoff)
    (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ) (i : I) (j : J) : AffineLine ℚ where
  slope := hedge.delta i + ∑ k, hedge.last k * (putLine (last.strike k) (Q j).lower).slope -
    (payout.coefficients (P i).lower (Q j).lower).2
  intercept := (∑ k, hedge.last k * (putLine (last.strike k) (Q j).lower).intercept) -
    (payout.coefficients (P i).lower (Q j).lower).1

private def splitPoint (early : AffineLine ℚ) (cell : HalfOpenCell ℚ) : ℚ :=
  cell.upper.elim (early.eval cell.lower) (fun u => min (early.eval cell.lower) (early.eval u))

variable [Fintype I] [Fintype J]

/-- Certify pointwise domination on every continuous cell and tail. The
terminal limits use the affine pieces on the corresponding sides. -/
def verifyDomination (hedge : TwoFixingHedge I K L) (first : FixingPutStrip K) (last : FixingPutStrip L)
    (payout : ThresholdPayoff) (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ) : Bool :=
  decide (∀ i k, (P i).verifyThreshold (first.strike k) = true) &&
  decide (∀ j k, (Q j).verifyThreshold (last.strike k) = true) &&
  payout.verifyPieces P Q &&
  decide (∀ i j, let a := hedge.earlyLine first P i
    let b := hedge.lateLine last payout P Q i j
    a.verifySeparable b (P i).lower (Q j).lower (splitPoint a (P i)) (P i).upper (Q j).upper = true)

/-- Quote cost for the two put strips including cash and the unit forward. -/
def verifyCost (hedge : TwoFixingHedge I K L) (first : FixingPutStrip K) (last : FixingPutStrip L)
    (cost : ℚ) : Bool :=
  decide ((∀ k, ((first.quote k).support (hedge.first k)).isSome) ∧
    (∀ k, ((last.quote k).support (hedge.last k)).isSome) ∧
    hedge.cash + hedge.forward + (∑ k, ((first.quote k).support (hedge.first k)).getD 0) +
      (∑ k, ((last.quote k).support (hedge.last k)).getD 0) = cost)

/-- Independently check both admissible cost and pointwise domination. -/
def verify (hedge : TwoFixingHedge I K L) (first : FixingPutStrip K) (last : FixingPutStrip L)
    (payout : ThresholdPayoff) (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ) (cost : ℚ) : Bool :=
  hedge.verifyDomination first last payout P Q && hedge.verifyCost first last cost

private theorem weighted_put_eval (strip : FixingPutStrip K) (position : K → ℚ)
    (cell : HalfOpenCell ℚ) (hc : ∀ k, cell.verifyThreshold (strip.strike k) = true)
    (x : ℝ) (hx : x ∈ cell.toReal) :
    let A : AffineLine ℚ := ⟨∑ k, position k * (putLine (strip.strike k) cell.lower).slope,
      ∑ k, position k * (putLine (strip.strike k) cell.lower).intercept⟩
    A.toReal.eval x = ∑ k, (position k : ℝ) * putPayoff (strip.strike k : ℝ) x := by
  dsimp only [AffineLine.toReal, AffineLine.eval]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, ← mul_add]
  exact congrArg ((position k : ℝ) * ·) (putLine_sound (hc k) hx)

omit [Fintype L] [Fintype I] in
private theorem earlyLine_sound (hedge : TwoFixingHedge I K L) (first : FixingPutStrip K)
    (P : I → HalfOpenCell ℚ) (i : I) (hc : ∀ k, (P i).verifyThreshold (first.strike k) = true)
    (x : ℝ) (hx : x ∈ (P i).toReal) :
    (hedge.earlyLine first P i).toReal.eval x =
      (hedge.cash : ℝ) + ((hedge.forward : ℝ) - (hedge.delta i : ℝ)) * x +
        ∑ k, (hedge.first k : ℝ) * putPayoff (first.strike k : ℝ) x := by
  rw [← weighted_put_eval first hedge.first (P i) hc x hx]
  dsimp only [earlyLine, AffineLine.toReal, AffineLine.eval]
  push_cast
  ring

omit [Fintype K] [Fintype I] [Fintype J] in
private theorem lateLine_sound (hedge : TwoFixingHedge I K L) (last : FixingPutStrip L)
    (payout : ThresholdPayoff) (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ) (i : I) (j : J)
    (hc : ∀ k, (Q j).verifyThreshold (last.strike k) = true) (hp : payout.verify (P i) (Q j) = true)
    (x y : ℝ) (hx : x ∈ (P i).toReal) (hy : y ∈ (Q j).toReal) :
    (hedge.lateLine last payout P Q i j).toReal.eval y =
      (hedge.delta i : ℝ) * y + (∑ k, (hedge.last k : ℝ) * putPayoff (last.strike k : ℝ) y) - payout.value x y := by
  rw [← weighted_put_eval last hedge.last (Q j) hc y hy, payout.value_eq_of_verify hp hx hy]
  dsimp only [lateLine, AffineLine.toReal, AffineLine.eval]
  push_cast
  ring

/-- The strategy acts on the observed first price, using its actual half-open cell. -/
noncomputable def dynamicPosition (hedge : TwoFixingHedge I K L) (P : HalfOpenPartition I) (x : ℝ) : ℝ :=
  hedge.delta (P.index x)

private theorem verifyDomination_cell_sound (hedge : TwoFixingHedge I K L)
    (first : FixingPutStrip K) (last : FixingPutStrip L) (payout : ThresholdPayoff)
    (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ)
    (h : hedge.verifyDomination first last payout P Q = true)
    {i : I} {j : J} {x y : ℝ} (hx : x ∈ (P i).toReal) (hy : y ∈ (Q j).toReal) :
    payout.value x y ≤ (hedge.cash : ℝ) + (hedge.forward : ℝ) * x +
      (∑ k, (hedge.first k : ℝ) * putPayoff (first.strike k : ℝ) x) +
      (∑ k, (hedge.last k : ℝ) * putPayoff (last.strike k : ℝ) y) + (hedge.delta i : ℝ) * (y - x) := by
  simp only [verifyDomination, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : ∀ i j, payout.verify (P i) (Q j) = true := of_decide_eq_true h.1.2
  have support_upper {cell : HalfOpenCell ℚ} {z : ℝ} (hz : z ∈ cell.toReal) :
      ∀ u ∈ cell.upper, z ≤ (u : ℝ) :=
    fun u hu => (hz.2 (u : ℝ) (Option.mem_map.mpr ⟨u, hu, rfl⟩)).le
  have hd := AffineLine.verifySeparable_sound (h.2 i j) hx.1 (support_upper hx) hy.1 (support_upper hy)
  rw [hedge.earlyLine_sound first P i (h.1.1.1 i) x hx,
    hedge.lateLine_sound last payout P Q i j (h.1.1.2 j) (hp i j) x y hx hy] at hd
  linarith

/-- An accepted domination certificate holds on the entire nonnegative quadrant. -/
theorem verifyDomination_sound (hedge : TwoFixingHedge I K L)
    (first : FixingPutStrip K) (last : FixingPutStrip L) (payout : ThresholdPayoff)
    (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ) (PR : HalfOpenPartition I) (QR : HalfOpenPartition J)
    (hP : PR.cell = fun i => (P i).toReal) (hQ : QR.cell = fun j => (Q j).toReal)
    (h : hedge.verifyDomination first last payout P Q = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    payout.value x y ≤ (hedge.cash : ℝ) + (hedge.forward : ℝ) * x +
      (∑ k, (hedge.first k : ℝ) * putPayoff (first.strike k : ℝ) x) +
      (∑ k, (hedge.last k : ℝ) * putPayoff (last.strike k : ℝ) y) + hedge.dynamicPosition PR x * (y - x) := by
  have hx' := PR.mem_index hx
  have hy' := QR.mem_index hy
  rw [hP] at hx'
  rw [hQ] at hy'
  exact hedge.verifyDomination_cell_sound first last payout P Q h hx' hy'

private theorem integrable_threshold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hz : Measurable Z) (k : ℝ) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => if k ≤ Z ω then f ω else g ω) μ := by
  classical
  have h := Integrable.piecewise (s := {ω | k ≤ Z ω}) (measurableSet_le measurable_const hz)
    hf.integrableOn hg.integrableOn
  convert h using 1
  funext ω
  by_cases hh : k ≤ Z ω <;> simp [Set.piecewise, hh]

private theorem payout_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y) (hiY : Integrable Y μ)
    (p : ThresholdPayoff) : Integrable (fun ω => p.value (X ω) (Y ω)) μ := by
  induction p with
  | affine c m => exact (integrable_const (c : ℝ)).add (hiY.const_mul (m : ℝ))
  | initialAtLeast k lo hi hlo hhi => exact integrable_threshold hx (k : ℝ) hhi hlo
  | terminalAtLeast k lo hi hlo hhi => exact integrable_threshold hy (k : ℝ) hhi hlo

private theorem cap_eq (b : Interval ℚ) (position : ℚ) (h : (b.support position).isSome) :
    b.toReal.support (position : ℝ) = some (((b.support position).getD 0 : ℚ) : ℝ) := by
  rw [b.support_toReal]
  cases he : b.support position with
  | none => simp [he] at h
  | some cap => simp

/-- An accepted semi-static hedge bounds the expected payout of every real
martingale model with the stated forward, support and put quotes. -/
theorem verify_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hedge : TwoFixingHedge I K L) (first : FixingPutStrip K) (last : FixingPutStrip L)
    (payout : ThresholdPayoff) (P : I → HalfOpenCell ℚ) (Q : J → HalfOpenCell ℚ)
    (PR : HalfOpenPartition I) (QR : HalfOpenPartition J)
    (hP : PR.cell = fun i => (P i).toReal) (hQ : QR.cell = fun j => (Q j).toReal)
    (cost : ℚ) (h : hedge.verify first last payout P Q cost = true)
    (X Y : Ω → ℝ) (hx : Measurable X) (hy : Measurable Y) (hiX : Integrable X μ) (hiY : Integrable Y μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) (hf : ∫ ω, X ω ∂μ = 1)
    (hM : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] X)
    (hfirst : ∀ k, ((first.quote k).toReal).Contains (∫ ω, putPayoff (first.strike k : ℝ) (X ω) ∂μ))
    (hlast : ∀ k, ((last.quote k).toReal).Contains (∫ ω, putPayoff (last.strike k : ℝ) (Y ω) ∂μ)) :
    (∫ ω, payout.value (X ω) (Y ω) ∂μ) ≤ (cost : ℝ) := by
  obtain ⟨hdom, hc⟩ := Bool.and_eq_true_iff.mp h
  have hcost : (∀ k, ((first.quote k).support (hedge.first k)).isSome) ∧
      (∀ k, ((last.quote k).support (hedge.last k)).isSome) ∧
      hedge.cash + hedge.forward + (∑ k, ((first.quote k).support (hedge.first k)).getD 0) +
        (∑ k, ((last.quote k).support (hedge.last k)).getD 0) = cost := of_decide_eq_true hc
  let strike : K ⊕ L → ℝ := Sum.elim (fun k => first.strike k) (fun k => last.strike k)
  let isLast : K ⊕ L → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let pos : K ⊕ L → ℝ := Sum.elim (fun k => hedge.first k) (fun k => hedge.last k)
  let quote : K ⊕ L → Interval ℝ := Sum.elim (fun k => (first.quote k).toReal) (fun k => (last.quote k).toReal)
  let cap : K ⊕ L → ℝ := Sum.elim (fun k => ((first.quote k).support (hedge.first k)).getD 0)
    (fun k => ((last.quote k).support (hedge.last k)).getD 0)
  have hband (k : K ⊕ L) : (quote k).Contains
      (∫ ω, putPayoff (strike k) (if isLast k then Y ω else X ω) ∂μ) := by
    rcases k with k | k
    · exact hfirst k
    · exact hlast k
  have hcap (k : K ⊕ L) : (quote k).support (pos k) = some (cap k) := by
    rcases k with k | k
    · exact cap_eq _ _ (hcost.1 k)
    · exact cap_eq _ _ (hcost.2.1 k)
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have hΔ : Measurable (hedge.dynamicPosition PR) :=
    (measurable_of_finite (fun i => (hedge.delta i : ℝ))).comp PR.measurable_index
  have hb (x : ℝ) : ‖hedge.dynamicPosition PR x‖ ≤ ∑ i, ‖(hedge.delta i : ℝ)‖ :=
    Finset.single_le_sum (f := fun i => ‖(hedge.delta i : ℝ)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (PR.index x))
  have hbound := twoFixing_put_hedge_upper payout.value hx hiX hiY hn hf hM (payout_integrable hx hy hiY payout)
    strike isLast (hedge.cash : ℝ) (hedge.forward : ℝ) 1 pos quote hband hcap hΔ
    (Filter.Eventually.of_forall fun ω => hb (X ω)) (fun x y hx hy => by
      simpa only [one_mul, Fintype.sum_sum_type, pos, isLast, strike, Sum.elim_inl, Sum.elim_inr,
        Bool.false_eq_true, ite_false, ite_true, ← add_assoc] using
        hedge.verifyDomination_sound first last payout P Q PR QR hP hQ hdom x y hx hy)
  have he : (hedge.cash : ℝ) + (hedge.forward : ℝ) + ∑ k, cap k = (cost : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp only [cap, Sum.elim_inl, Sum.elim_inr, ← add_assoc]
    exact_mod_cast hcost.2.2
  simpa only [one_mul, he] using hbound

/-- A portable exact hedge certificate for verified rational price grids. -/
structure Instance (n m : ℕ) (K L : Type*) [Fintype K] [Fintype L] where
  initial : RationalCutGrid n
  terminal : RationalCutGrid m
  first : FixingPutStrip K
  last : FixingPutStrip L
  payout : ThresholdPayoff
  hedge : TwoFixingHedge (Fin (n + 1)) K L
  cost : ℚ
  accepted : hedge.verify first last payout initial.cell terminal.cell cost = true

/-- The expected physical payoff is bounded by the certified portfolio cost. -/
theorem Instance.price_bound {n m : ℕ} (certificate : Instance n m K L)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hx : Measurable X) (hy : Measurable Y) (hiX : Integrable X μ) (hiY : Integrable Y μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) (hf : ∫ ω, X ω ∂μ = 1)
    (hM : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] X)
    (hfirst : ∀ k, ((certificate.first.quote k).toReal).Contains
      (∫ ω, putPayoff (certificate.first.strike k : ℝ) (X ω) ∂μ))
    (hlast : ∀ k, ((certificate.last.quote k).toReal).Contains
      (∫ ω, putPayoff (certificate.last.strike k : ℝ) (Y ω) ∂μ)) :
    (∫ ω, certificate.payout.value (X ω) (Y ω) ∂μ) ≤ (certificate.cost : ℝ) :=
  certificate.hedge.verify_sound certificate.first certificate.last certificate.payout
    certificate.initial.cell certificate.terminal.cell certificate.initial.partition certificate.terminal.partition
    rfl rfl certificate.cost certificate.accepted X Y hx hy hiX hiY hn hf hM hfirst hlast

end TwoFixingHedge

end DufetelleMath.MathematicalFinance
