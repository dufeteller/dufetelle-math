import DufetelleMath.MathematicalFinance.OneFixingShiftedAtoms
import DufetelleMath.MathematicalFinance.ClosureSmallSteps
import DufetelleMath.MathematicalFinance.OneFixingClosure

/-! The finite closed program of V13, Lemma 53.2 and its physical reconstruction. -/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization DufetelleMath.Probability

/-- Bounded measurable payoff with explicit point values and affine open pieces. -/
structure ClosurePayoff {I : Type*} (P : HalfOpenPartition I) where
  payoff : ℝ → ℝ
  pieces : OneFixingAffinePieces I
  compatible : pieces.Compatible P payoff
  measurable : Measurable payoff
  bounded : ∃ C : ℝ, ∀ x, 0 ≤ x → |payoff x| ≤ C
  tailSlope : ∀ i, (P.cell i).upper = none → (pieces.openLine i).slope = 0

namespace ClosurePayoff

variable {I B : Type*} {P : HalfOpenPartition I}

/-- There is no change in a tail payoff when the reserve stays beyond all cuts. -/
theorem eq_past_cutoff (p : ClosurePayoff P) {L x y : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ i, (P.cell i).lower ≤ L) (hu : ∀ i u, u ∈ (P.cell i).upper → u ≤ L)
    (hx : L < x) (hy : L < y) : p.payoff x = p.payoff y := by
  let i := P.index x
  have hix : x ∈ P.cell i := P.mem_index (hL.trans hx.le)
  have ht : (P.cell i).upper = none := by
    cases he : (P.cell i).upper with
    | none => rfl
    | some u =>
      have hh := hix.2 u (by simp [he])
      have huL := hu i u (by simp [he])
      exact (not_lt_of_ge (huL.trans hx.le) hh).elim
  have hp (z : ℝ) (hz : L < z) : z ∈ HalfOpenPartition.openPart P i := by
    refine ⟨⟨(hlo i).trans hz.le, ?_⟩, ?_⟩
    · simp [ht]
    · exact (lt_of_le_of_lt (hlo i) hz).ne'
  rw [p.compatible.2 i _ (hp x hx), p.compatible.2 i _ (hp y hy)]
  simp [AffineLine.eval, p.tailSlope i ht]

theorem integrable (p : ClosurePayoff P) (market : OneFixingMarket B) (law : market.Law) :
    Integrable p.payoff (law.val : Measure ℝ) := by
  obtain ⟨C, hC⟩ := p.bounded
  exact market.integrable_of_bounded law p.measurable hC

end ClosurePayoff

/-- The observed puts, candidate disclosures and target on the same split grid. -/
structure OneFixingClosedProgram (I K S : Type*) where
  partition : HalfOpenPartition I
  market : OneFixingMarket K
  lower : K → ℝ
  upper : K → ℝ
  bands : ∀ k, market.quotes k = ⟨some (lower k), some (upper k)⟩
  put : K → ClosurePayoff partition
  put_eq : ∀ k, (put k).payoff = putPayoff (market.strikes k)
  target : ClosurePayoff partition
  signal : S → ClosurePayoff partition
  width : S → ℝ
  width_pos : ∀ s, 0 < width s

namespace OneFixingClosedProgram

open OneFixingOuterColumns

variable {I K S : Type*} [Fintype I] [Fintype K] [Fintype S]
  (D : OneFixingClosedProgram I K S)

local notation "Columns" => I ⊕ (I × Bool)

noncomputable def closedPrice (p : ClosurePayoff D.partition) (w : Columns → ℝ) : ℝ :=
  dot (p.pieces.columnValue D.partition) w

/-- The admissibility constraints after introducing the recession coordinate. -/
def Feasible (w : Columns → ℝ) : Prop :=
  (∀ c, 0 ≤ w c) ∧ IsFiniteProbabilityMass (probabilityMass D.partition w) ∧
  dot ((underlyingPieces D.partition).columnValue D.partition) w = D.market.forward ∧
  ∀ k, D.lower k ≤ D.closedPrice (D.put k) w ∧ D.closedPrice (D.put k) w ≤ D.upper k

/-- The book's one-fixing anchor has strict quote slack and a positive atom
strictly beyond all grid and strike breakpoints. -/
structure Anchor (D : OneFixingClosedProgram I K S) where
  law : D.market.Law
  cutoff : ℝ
  reserve : ℝ
  cutoff_nonnegative : 0 ≤ cutoff
  reserve_gt : cutoff < reserve
  reserve_mass : 0 < (law.val : Measure ℝ).real {reserve}
  lower_le_cutoff : ∀ i, (D.partition.cell i).lower ≤ cutoff
  upper_le_cutoff : ∀ i u, u ∈ (D.partition.cell i).upper → u ≤ cutoff
  strike_le_cutoff : ∀ k, D.market.strikes k ≤ cutoff
  bands_strict : ∀ k,
    let a := D.market.putPrice law (D.market.strikes k)
    D.lower k < a ∧ a < D.upper k

private noncomputable def unitPieces : OneFixingAffinePieces I where
  point _ := 1
  openLine _ := ⟨0, 1⟩

omit [Fintype K] [Fintype S] in
private theorem mass_weights (law : D.market.Law) :
    IsFiniteProbabilityMass (probabilityMass D.partition (weights D.partition law.val)) := by
  classical
  have h := integral_eq_dot_weights D.partition (law.val : Measure ℝ) law.2.1 law.2.2.1
    (fun _ => 1) (integrable_const _) unitPieces
    ⟨fun _ => rfl, fun _ _ _ => by simp [unitPieces, AffineLine.eval]⟩
  have hsum : (∑ c, probabilityMass D.partition (weights D.partition law.val) c) =
      dot (unitPieces.columnValue D.partition) (weights D.partition law.val) := by
    unfold dot
    apply Finset.sum_congr rfl
    rintro (i | ⟨i, b⟩) _ <;>
      simp [probabilityMass, unitPieces, OneFixingAffinePieces.columnValue]
  refine ⟨?_, ?_⟩
  · intro c
    rcases c with i | ⟨i, b⟩
    · change 0 ≤ weights D.partition (law.val : Measure ℝ) (.inl i)
      exact weights_nonnegative D.partition _ law.2.2.1 _
    · apply mul_nonneg _ (weights_nonnegative D.partition _ law.2.2.1 _)
      unfold HalfOpenCell.columnMass
      split <;> norm_num
  · rw [hsum, ← h]
    simp

omit [Fintype K] [Fintype S] in
/-- Every physical market law supplies a real feasible point of the closed program. -/
theorem feasible_of_law (law : D.market.Law) :
    D.Feasible (weights D.partition law.val) := by
  refine ⟨weights_nonnegative D.partition _ law.2.2.1, mass_weights D law, ?_, ?_⟩
  · have h := integral_eq_dot_weights D.partition (law.val : Measure ℝ) law.2.1 law.2.2.1
      (fun x => x) law.2.2.1 (underlyingPieces D.partition)
      ⟨fun _ => rfl, fun _ _ _ => by simp [underlyingPieces, AffineLine.eval]⟩
    exact h.symm.trans law.2.2.2.1
  · intro k
    have h := integral_eq_dot_weights D.partition (law.val : Measure ℝ)
      law.2.1 law.2.2.1 (D.put k).payoff ((D.put k).integrable D.market law)
      (D.put k).pieces (D.put k).compatible
    have hq := law.2.2.2.2 k
    rw [D.bands k, ← D.put_eq k, h] at hq
    exact hq

omit [Fintype K] [Fintype S] in
/-- Every physical payoff has the same price on its compressed coordinate vector. -/
theorem closedPrice_of_law (law : D.market.Law) (p : ClosurePayoff D.partition) :
    D.closedPrice p (weights D.partition law.val) = D.market.price law p.payoff :=
  (integral_eq_dot_weights D.partition (law.val : Measure ℝ) law.2.1 law.2.2.1
    p.payoff (p.integrable D.market law) p.pieces p.compatible).symm

/-- A slope bound for a payoff on the finite collection of open cells. -/
noncomputable def slopeBound (p : ClosurePayoff D.partition) : ℝ :=
  ∑ i, |(p.pieces.openLine i).slope|

omit [Fintype K] [Fintype S] in
theorem slopeBound_nonneg (p : ClosurePayoff D.partition) : 0 ≤ D.slopeBound p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype K] [Fintype S] in
theorem abs_slope_le (p : ClosurePayoff D.partition) (i : I) :
    |(p.pieces.openLine i).slope| ≤ D.slopeBound p :=
  Finset.single_le_sum (fun j _ => abs_nonneg ((p.pieces.openLine j).slope)) (Finset.mem_univ i)

/-- A bound common to the observed put strips. -/
noncomputable def putSlopeBound : ℝ := ∑ k, D.slopeBound (D.put k)

omit [Fintype S] in
theorem putSlopeBound_nonneg : 0 ≤ D.putSlopeBound :=
  Finset.sum_nonneg fun k _ => D.slopeBound_nonneg (D.put k)

omit [Fintype S] in
theorem slopeBound_put_le (k : K) : D.slopeBound (D.put k) ≤ D.putSlopeBound :=
  Finset.single_le_sum (fun j _ => D.slopeBound_nonneg (D.put j)) (Finset.mem_univ k)

omit [Fintype S] in
/-- Record the exact measure of the admissible approximation as well as its prices. -/
private theorem realize_with_anchor_measure (a : D.Anchor) {w : Columns → ℝ} (hw : D.Feasible w)
    {t δ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ)
    (hu : ∀ i u, u ∈ (D.partition.cell i).upper → δ < u - (D.partition.cell i).lower)
    (hr : δ < t * (a.law.val : Measure ℝ).real {a.reserve} * (a.reserve - a.cutoff))
    (hmargin : ∀ k,
      let q := D.market.putPrice a.law (D.market.strikes k)
      D.putSlopeBound * δ ≤ t * (q - D.lower k) ∧ D.putSlopeBound * δ ≤ t * (D.upper k - q)) :
    ∃ law : D.market.Law,
      (law.val : Measure ℝ) = OneFixingMarket.correctedAnchorMix
        (shiftedLaw D.partition hw.2.1 δ) a.law.val a.reserve t
        (∑ c, excessMoment D.partition w c) (shiftError D.partition w δ) ∧
      ∀ p : ClosurePayoff D.partition,
      D.market.price law p.payoff =
        (1 - t) * (∫ x, p.payoff x ∂(shiftedLaw D.partition hw.2.1 δ : Measure ℝ)) +
        t * D.market.price a.law p.payoff := by
  let seed := shiftedLaw D.partition hw.2.1 δ
  let gap := ∑ c, excessMoment D.partition w c
  let error := shiftError D.partition w δ
  have hg : 0 ≤ gap := by
    apply Finset.sum_nonneg
    rintro (i | ⟨i, b⟩) _
    · simp [excessMoment]
    · cases b
      · simp [excessMoment]
      · simp only [excessMoment]
        split
        · exact hw.1 _
        · exact le_rfl
  have hsmall : |error| < t * (a.law.val : Measure ℝ).real {a.reserve} * (a.reserve - a.cutoff) :=
    (abs_shiftError_le D.partition hw.2.1 hδ.le).trans_lt hr
  have hmean : (∫ x, x ∂(seed : Measure ℝ)) = D.market.forward - gap + error :=
    (shiftedLaw_mean D.partition hw.2.1 δ).trans
      (congrArg (fun z => z - gap + error) hw.2.2.1)
  have hputerror (k : K) :
      |(∫ x, putPayoff (D.market.strikes k) x ∂(seed : Measure ℝ)) - D.closedPrice (D.put k) w|
        ≤ D.putSlopeBound * δ := by
    simp_rw [← D.put_eq k]
    apply (integral_shiftedLaw_error D.partition hw.2.1 hw.1 hδ hu _ (D.put k).measurable
      (D.put k).pieces (D.put k).compatible (D.slopeBound_nonneg (D.put k))
      (D.abs_slope_le (D.put k)) (D.put k).tailSlope).trans
    exact mul_le_mul_of_nonneg_right (D.slopeBound_put_le k) hδ.le
  let μ := OneFixingMarket.correctedAnchorMix seed a.law.val a.reserve t gap error
  let _ : IsProbabilityMeasure μ :=
    OneFixingMarket.correctedAnchorMix_probability seed a.law.val a.reserve gap error ht.le ht1
  have hμ : D.market.Admissible μ.toProbabilityMeasure :=
    D.market.admissible_correctedAnchorMix seed a.law ht ht1 hg a.cutoff_nonnegative a.reserve_gt.le
      a.reserve_mass hsmall (ae_nonnegative_shiftedLaw D.partition hw.2.1 hδ hu)
      (integrable_shiftedLaw D.partition hw.2.1 δ measurable_id) hmean
      D.lower D.upper (fun k => D.closedPrice (D.put k) w)
      D.bands hw.2.2.2 a.strike_le_cutoff hputerror hmargin
  refine ⟨⟨μ.toProbabilityMeasure, hμ⟩, rfl, fun p => ?_⟩
  have hdest : a.cutoff < OneFixingMarket.correctedAnchorDestination
      (a.law.val : Measure ℝ) a.reserve t gap error :=
    closure_reserve_gt ht ht1 a.reserve_mass hg hsmall
  exact OneFixingMarket.integral_correctedAnchorMix_of_tail seed a.law.val ht.le ht1
    (integrable_shiftedLaw D.partition hw.2.1 δ p.measurable) (p.integrable D.market a.law)
    (p.eq_past_cutoff a.cutoff_nonnegative a.lower_le_cutoff a.upper_le_cutoff hdest a.reserve_gt)

omit [Fintype S] in
/-- The perturbed and corrected law is admissible and its prices are the
usual mixed prices of the physical seed and the strict anchor. -/
theorem realize_with_anchor (a : D.Anchor) {w : Columns → ℝ} (hw : D.Feasible w)
    {t δ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ)
    (hu : ∀ i u, u ∈ (D.partition.cell i).upper → δ < u - (D.partition.cell i).lower)
    (hr : δ < t * (a.law.val : Measure ℝ).real {a.reserve} * (a.reserve - a.cutoff))
    (hmargin : ∀ k,
      let q := D.market.putPrice a.law (D.market.strikes k)
      D.putSlopeBound * δ ≤ t * (q - D.lower k) ∧ D.putSlopeBound * δ ≤ t * (D.upper k - q)) :
    ∃ law : D.market.Law, ∀ p : ClosurePayoff D.partition,
      D.market.price law p.payoff =
        (1 - t) * (∫ x, p.payoff x ∂(shiftedLaw D.partition hw.2.1 δ : Measure ℝ)) +
        t * D.market.price a.law p.payoff := by
  obtain ⟨law, -, hprice⟩ := D.realize_with_anchor_measure a hw ht ht1 hδ hu hr hmargin
  exact ⟨law, hprice⟩

/-- Compatibility after receiving new quotations, stated as price differences. -/
def PhysicalPair (lo hi : D.market.Law) : Prop :=
  ∀ j, |D.market.price lo (D.signal j).payoff - D.market.price hi (D.signal j).payoff| ≤ D.width j

/-- The two-copy finite closed program before the lateral atoms are moved. -/
def ClosedPair (lo hi : Columns → ℝ) : Prop :=
  D.Feasible lo ∧ D.Feasible hi ∧
  ∀ j, |D.closedPrice (D.signal j) lo - D.closedPrice (D.signal j) hi| ≤ D.width j

/-- Two closed feasible vectors can be approached by physical prices while
honoring the same forward, old quote bands and acquired quote widths. -/
theorem exists_physicalPair_close_with (a : D.Anchor) {w v : Columns → ℝ} (h : D.ClosedPair w v)
    (P : Measure ℝ → Prop)
    (hp : ∀ n : ℕ, P (OneFixingMarket.correctedAnchorMix
      (shiftedLaw D.partition h.1.2.1 ((mixStep n) ^ 2)) a.law.val a.reserve (mixStep n)
      (∑ c, excessMoment D.partition w c) (shiftError D.partition w ((mixStep n) ^ 2))))
    (hq : ∀ n : ℕ, P (OneFixingMarket.correctedAnchorMix
      (shiftedLaw D.partition h.2.1.2.1 ((mixStep n) ^ 2)) a.law.val a.reserve (mixStep n)
      (∑ c, excessMoment D.partition v c) (shiftError D.partition v ((mixStep n) ^ 2))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lo hi : D.market.Law, P lo.val ∧ P hi.val ∧ D.PhysicalPair lo hi ∧
      |(D.market.price lo D.target.payoff - D.market.price hi D.target.payoff) -
        (D.closedPrice D.target w - D.closedPrice D.target v)| < ε := by
  let δ (n : ℕ) := (mixStep n) ^ 2
  have hwid : ∀ᶠ n in atTop, ∀ i u, u ∈ (D.partition.cell i).upper →
      δ n < u - (D.partition.cell i).lower := by
    rw [eventually_all]
    intro i
    cases hu : (D.partition.cell i).upper with
    | none => exact Eventually.of_forall fun _ _ hu' => by simp at hu'
    | some u =>
      have hh := eventually_square_lt (sub_pos.mpr ((D.partition.cell i).lower_lt_upper u (by simp [hu])))
      filter_upwards [hh] with n hn u' hm
      have he : u = u' := by simpa [hu] using hm
      exact he ▸ hn
  have hr : ∀ᶠ n in atTop, δ n <
      mixStep n * (a.law.val : Measure ℝ).real {a.reserve} * (a.reserve - a.cutoff) := by
    have hh := eventually_square_lt_step (mul_pos a.reserve_mass (sub_pos.mpr a.reserve_gt))
    simpa [δ, mul_assoc] using hh
  have hmargins : ∀ᶠ n in atTop, ∀ k,
      let q := D.market.putPrice a.law (D.market.strikes k)
      D.putSlopeBound * δ n ≤ mixStep n * (q - D.lower k) ∧
        D.putSlopeBound * δ n ≤ mixStep n * (D.upper k - q) := by
    rw [eventually_all]
    intro k
    exact (eventually_square_le D.putSlopeBound_nonneg (sub_pos.mpr (a.bands_strict k).1)).and
      (eventually_square_le D.putSlopeBound_nonneg (sub_pos.mpr (a.bands_strict k).2))
  have hs : ∀ᶠ n in atTop, ∀ j,
      2 * (D.slopeBound (D.signal j) * δ n) ≤ mixStep n * D.width j := by
    rw [eventually_all]
    intro j
    have hh := eventually_square_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (D.slopeBound_nonneg (D.signal j))) (D.width_pos j)
    simpa [δ, mul_assoc] using hh
  have htarget (z : Columns → ℝ) : ∀ᶠ n in atTop,
      D.slopeBound D.target * δ n + mixStep n *
        |D.market.price a.law D.target.payoff - D.closedPrice D.target z| < ε / 2 :=
    eventually_mix_error_lt (div_pos hε (by norm_num))
  obtain ⟨n, hwidth, hreserve, hmargin, hsignal, htw, htv⟩ :=
    (hwid.and (hr.and (hmargins.and (hs.and ((htarget w).and (htarget v)))))).exists
  have ht := mixStep_pos n
  have ht1 := mixStep_le_one n
  have hδ : 0 < δ n := pow_pos ht 2
  obtain ⟨lo, hloμ, hlo⟩ := D.realize_with_anchor_measure a h.1 ht ht1 hδ hwidth hreserve hmargin
  obtain ⟨hi, hhiμ, hhi⟩ := D.realize_with_anchor_measure a h.2.1 ht ht1 hδ hwidth hreserve hmargin
  have happrox {z : Columns → ℝ} (hz : D.Feasible z) (p : ClosurePayoff D.partition) :
      |(∫ x, p.payoff x ∂(shiftedLaw D.partition hz.2.1 (δ n) : Measure ℝ)) -
        D.closedPrice p z| ≤ D.slopeBound p * δ n :=
    integral_shiftedLaw_error D.partition hz.2.1 hz.1 hδ hwidth p.payoff p.measurable
      p.pieces p.compatible (D.slopeBound_nonneg p) (D.abs_slope_le p) p.tailSlope
  refine ⟨lo, hi, hloμ.symm ▸ hp n, hhiμ.symm ▸ hq n, ?_, ?_⟩
  · intro j
    rw [hlo, hhi]
    exact closure_signal_le ht.le ht1 (h.2.2 j)
      (happrox h.1 (D.signal j)) (happrox h.2.1 (D.signal j)) (hsignal j)
  · have hleft := (abs_mixed_error_le ht.le ht1 (happrox h.1 D.target)).trans_lt htw
    have hright := (abs_mixed_error_le ht.le ht1 (happrox h.2.1 D.target)).trans_lt htv
    rw [← hlo] at hleft
    rw [← hhi] at hright
    calc
      _ = |(D.market.price lo D.target.payoff - D.closedPrice D.target w) +
          -(D.market.price hi D.target.payoff - D.closedPrice D.target v)| := by congr 1; ring
      _ ≤ |D.market.price lo D.target.payoff - D.closedPrice D.target w| +
          |-(D.market.price hi D.target.payoff - D.closedPrice D.target v)| := abs_add_le _ _
      _ < ε := by rw [abs_neg]; linarith

/-- Physical pairs approximate the objective while satisfying all quoted bands and widths. -/
theorem exists_physicalPair_close (a : D.Anchor) {w v : Columns → ℝ} (h : D.ClosedPair w v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lo hi : D.market.Law, D.PhysicalPair lo hi ∧
      |(D.market.price lo D.target.payoff - D.market.price hi D.target.payoff) -
        (D.closedPrice D.target w - D.closedPrice D.target v)| < ε := by
  obtain ⟨lo, hi, -, -, hp, hprice⟩ := D.exists_physicalPair_close_with a h
    (fun _ => True) (fun _ => trivial) (fun _ => trivial) hε
  exact ⟨lo, hi, hp, hprice⟩

end OneFixingClosedProgram

end DufetelleMath.MathematicalFinance
