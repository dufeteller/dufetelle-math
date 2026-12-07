import DufetelleMath.MathematicalFinance.TwoTimeCellExtraction
import Foundations.Probability.FiniteRealLaw

/-!
# Simultaneous compression of two-time martingale laws

Real probability measures are reconstructed from strictly admissible cell
tables. The final theorem gives V13, Theorem 56.1 for any finite family of laws,
including the one-model and two-model cases.
-/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.TwoTimeCellMoments

open DufetelleMath.Probability

variable {H I J : Type*} [Fintype H] [Fintype I] [Fintype J]
  (D : TwoTimeCellMoments ℝ H I J)

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

omit [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- The normalized joint weight table on the reconstructed labels. -/
theorem atomProbabilityMass (hD : D.Valid) (h : H) :
    IsFiniteProbabilityMass (fun p : I × (J × Bool) => D.atomMass h p.1 p.2.1 p.2.2) := by
  refine ⟨fun p => D.atomMass_nonneg hD h p.1 p.2.1 p.2.2, ?_⟩
  rw [Fintype.sum_prod_type]
  simpa only [D.sum_row_atoms] using (hD.2.2 h).1

/-- A real (possibly irrational) probability measure on the two observation labels. -/
noncomputable def law (hD : D.Valid) (h : H) : Measure (I × (J × Bool)) :=
  (D.atomProbabilityMass hD h).toMeasure

instance (hD : D.Valid) (h : H) : IsProbabilityMeasure (D.law hD h) :=
  inferInstanceAs (IsProbabilityMeasure (D.atomProbabilityMass hD h).toMeasure)

theorem integral_law (hD : D.Valid) (h : H) (f : I × (J × Bool) → ℝ) :
    ∫ ω, f ω ∂D.law hD h = ∑ i, ∑ j, ∑ b, D.atomMass h i j b * f (i, j, b) := by
  rw [law, (D.atomProbabilityMass hD h).integral_eq_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

/-- The physical coordinates of the reconstructed martingale. -/
noncomputable def price (h : H) (t : Fin 2) (p : I × (J × Bool)) : ℝ :=
  if t = 0 then D.initialNode h p.1 else D.terminalNode p.2.1 p.2.2

theorem conditionalMean_law (hD : D.Valid) (h : H) :
    (D.law hD h)[(fun ω => D.terminalNode ω.2.1 ω.2.2) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[D.law hD h]
      fun ω => D.initialNode h ω.1 := by
  classical
  have hm : MeasurableSpace.comap (Prod.fst : I × (J × Bool) → I) inferInstance ≤
      (inferInstance : MeasurableSpace (I × (J × Bool))) := measurable_fst.comap_le
  have hX : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : I × (J × Bool) → I)
      inferInstance] (fun ω : I × (J × Bool) => D.initialNode h ω.1) :=
    ((measurable_of_finite (D.initialNode h)).comp (comap_measurable Prod.fst)).stronglyMeasurable
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm .of_finite
    (fun s _ _ => Integrable.integrableOn .of_finite) ?_ hX.aestronglyMeasurable
  intro s hs _
  have hsfull : MeasurableSet s := hm s hs
  obtain ⟨a, _, rfl⟩ := hs
  rw [← integral_indicator hsfull, ← integral_indicator hsfull, D.integral_law, D.integral_law]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ a
  · have hrow := D.sum_row_atom_moments hD h i
    rw [Fintype.sum_prod_type] at hrow
    simp only [Set.mem_preimage, hi, Set.indicator_of_mem, ← Finset.sum_mul, D.sum_atoms]
    exact (by simpa only [rowMass, mul_comm] using hrow.symm)
  · simp [Set.indicator_of_notMem, hi]

/-- The reconstruction is a Mathlib martingale, even with arbitrary real masses. -/
theorem martingale_law (hD : D.Valid) (h : H) :
    Martingale (D.price h) RationalTwoTimeLaw.filtration (D.law hD h) := by
  have hadapted : StronglyAdapted (RationalTwoTimeLaw.filtration (I := I) (J := J × Bool))
      (D.price h) := by
    intro t
    fin_cases t
    · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun ω : I × (J × Bool) => D.initialNode h ω.1)
      exact ((measurable_of_finite (D.initialNode h)).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    · change StronglyMeasurable (fun ω : I × (J × Bool) => D.terminalNode ω.2.1 ω.2.2)
      exact (measurable_of_finite _).stronglyMeasurable
  refine ⟨hadapted, ?_⟩
  intro s t hst
  fin_cases s <;> fin_cases t
  · exact (condExp_of_stronglyMeasurable (Filtration.le _ _) (hadapted 0) .of_finite).eventuallyEq
  · exact D.conditionalMean_law hD h
  · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hst |>.elim
  · exact (condExp_of_stronglyMeasurable (Filtration.le _ _) (hadapted 1) .of_finite).eventuallyEq

attribute [local instance] Classical.propDecidable

private theorem map_law_initial_apply (hD : D.Valid) (h : H) (s : Set ℝ)
    (hs : MeasurableSet s) :
    ((D.law hD h).map (D.price h 0)).real s =
      ∑ i, (if D.initialNode h i ∈ s then D.rowMass h i else 0) := by
  classical
  rw [map_measureReal_apply (measurable_of_finite _) hs, law,
    (D.atomProbabilityMass hD h).measureReal_eq_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : D.initialNode h i ∈ s
  · simpa [price, hi] using D.sum_row_atoms h i
  · simp [price, hi]

private theorem map_law_terminal_apply (hD : D.Valid) (h : H) (s : Set ℝ)
    (hs : MeasurableSet s) :
    ((D.law hD h).map (D.price h 1)).real s =
      ∑ jb : J × Bool, (if D.terminalNode jb.1 jb.2 ∈ s then
        ∑ i, D.atomMass h i jb.1 jb.2 else 0) := by
  classical
  rw [map_measureReal_apply (measurable_of_finite _) hs, law,
    (D.atomProbabilityMass hD h).measureReal_eq_sum, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro jb _
  have hone : (1 : Fin 2) ≠ 0 := by decide
  by_cases hmem : D.terminalNode jb.1 jb.2 ∈ s <;> simp [price, hone, hmem]

/-- Equal cell moments yield equal physical marginal measures in both reconstructions. -/
theorem marginal_measures_law_eq (hD : D.Valid) {h k : H}
    (hm : ∀ i, D.rowMass h i = D.rowMass k i)
    (he : ∀ i, D.rowMoment h i = D.rowMoment k i)
    (hn : ∀ j, ∑ i, D.mass h i j = ∑ i, D.mass k i j)
    (hz : ∀ j, ∑ i, D.moment h i j = ∑ i, D.moment k i j) :
    (D.law hD h).map (D.price h 0) = (D.law hD k).map (D.price k 0) ∧
      (D.law hD h).map (D.price h 1) = (D.law hD k).map (D.price k 1) := by
  constructor
  · ext s hs
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    change ((D.law hD h).map (D.price h 0)).real s =
      ((D.law hD k).map (D.price k 0)).real s
    rw [D.map_law_initial_apply hD h s hs, D.map_law_initial_apply hD k s hs]
    apply Finset.sum_congr rfl
    intro i _
    simp only [initialNode, hm i, he i]
    rfl
  · ext s hs
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    change ((D.law hD h).map (D.price h 1)).real s =
      ((D.law hD k).map (D.price k 1)).real s
    rw [D.map_law_terminal_apply hD h s hs, D.map_law_terminal_apply hD k s hs]
    apply Finset.sum_congr rfl
    intro jb _
    rw [D.sum_column_atoms_eq jb.1 (hn jb.1) (hz jb.1) jb.2]

/-- The reconstructed real expectation of a compatible payoff is the cell formula. -/
theorem integral_payoff_law (hD : D.Valid) (h : H) (p : PayoffPieces ℝ I J)
    (payoff : ℝ → ℝ → ℝ)
    (hpay : ∀ i j x y, x ∈ D.initialCell i → y ∈ D.terminalCell j →
      payoff x y = p.constant i + p.initialSlope i * x +
        (p.terminalConstant i j + p.terminalSlope i j * y)) :
    ∫ ω, payoff (D.price h 0 ω) (D.price h 1 ω) ∂D.law hD h =
      ∑ i, ((p.constant i * D.rowMass h i + p.initialSlope i * D.rowMoment h i) +
        ∑ j, (p.terminalConstant i j * D.mass h i j + p.terminalSlope i j * D.moment h i j)) := by
  rw [D.integral_law]
  have hone : (1 : Fin 2) ≠ 0 := by decide
  have hpiece (i : I) (j : J) (b : Bool) :
      payoff (D.price h 0 (i, j, b)) (D.price h 1 (i, j, b)) =
        p.constant i + p.initialSlope i * D.initialNode h i +
          (p.terminalConstant i j + p.terminalSlope i j * D.terminalNode j b) := by
    simpa [price, hone] using hpay i j _ _ (D.initialNode_mem hD h i) (D.terminalNode_mem hD j b)
  simp only [hpiece]
  exact D.sum_payoff hD p h

omit [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem price_nonnegative (h : H) (hD : D.Valid)
    (hfirst : ∀ i, 0 ≤ (D.initialCell i).lower)
    (hlast : ∀ j, 0 ≤ (D.terminalCell j).lower) (t : Fin 2) (ω : I × (J × Bool)) :
    0 ≤ D.price h t ω := by
  by_cases ht : t = 0
  · simpa [price, ht] using (hfirst ω.1).trans (D.initialNode_mem hD h ω.1).1
  · simpa [price, ht] using (hlast ω.2.1).trans (D.terminalNode_mem hD ω.2.1 ω.2.2).1

theorem integral_price_zero (hD : D.Valid) (h : H) : ∫ ω, D.price h 0 ω ∂D.law hD h = 1 := by
  let p : PayoffPieces ℝ I J := ⟨fun _ => 0, fun _ => 1, fun _ _ => 0, fun _ _ => 0⟩
  have hp := D.integral_payoff_law hD h p (fun x _ => x) (by intros; simp [p])
  simpa [p, (hD.2.2 h).2] using hp

theorem integral_price_one (hD : D.Valid) (h : H) : ∫ ω, D.price h 1 ω ∂D.law hD h = 1 := by
  let p : PayoffPieces ℝ I J := ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 1⟩
  have hp := D.integral_payoff_law hD h p (fun _ y => y) (by intros; simp [p])
  simpa [p, rowMoment] using hp.trans (show _ = 1 from by simpa [p, rowMoment] using (hD.2.2 h).2)

section Compression

open DufetelleMath.MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Simultaneous finite compression. All compatible payoffs are preserved on the
same reconstruction, and common initial and terminal marginals remain common.
The reconstructed measures use one initial label per cell and two terminal
labels per cell, with the same terminal nodes across all models. -/
theorem compress_partition_laws (P : HalfOpenPartition I) (Q : HalfOpenPartition J)
    (X Y : H → Ω → ℝ) (μ : H → Measure Ω) [∀ h, IsProbabilityMeasure (μ h)]
    (hx : ∀ h, Measurable (X h)) (hy : ∀ h, Measurable (Y h))
    (hiX : ∀ h, Integrable (X h) (μ h)) (hiY : ∀ h, Integrable (Y h) (μ h))
    (hnX : ∀ h, 0 ≤ᵐ[μ h] X h) (hnY : ∀ h, 0 ≤ᵐ[μ h] Y h)
    (hmean : ∀ h, ∫ ω, Y h ω ∂μ h = 1)
    (hM : ∀ h, (μ h)[Y h | MeasurableSpace.comap (X h) inferInstance] =ᵐ[μ h] X h) :
    let D := ofLaws P.cell Q.cell P.index Q.index X Y μ
    ∃ hD : D.Valid,
      (∀ h, Martingale (D.price h) DufetelleMath.Probability.RationalTwoTimeLaw.filtration (D.law hD h) ∧
        (∀ t ω, 0 ≤ D.price h t ω) ∧
        (∫ ω, D.price h 0 ω ∂D.law hD h) = 1 ∧
        (∫ ω, D.price h 1 ω ∂D.law hD h) = 1) ∧
      (∀ h k, (μ h).map (X h) = (μ k).map (X k) →
        (μ h).map (Y h) = (μ k).map (Y k) →
        (D.law hD h).map (D.price h 0) = (D.law hD k).map (D.price k 0) ∧
        (D.law hD h).map (D.price h 1) = (D.law hD k).map (D.price k 1)) ∧
      (∀ h (p : PayoffPieces ℝ I J) (payoff : ℝ → ℝ → ℝ),
        (∀ i j x y, x ∈ P.cell i → y ∈ Q.cell j →
          payoff x y = p.constant i + p.initialSlope i * x +
            (p.terminalConstant i j + p.terminalSlope i j * y)) →
        (∫ ω, payoff (D.price h 0 ω) (D.price h 1 ω) ∂D.law hD h) =
          ∫ ω, payoff (X h ω) (Y h ω) ∂μ h) := by
  dsimp only
  have hcX (h : H) : ∀ᵐ ω ∂μ h, X h ω ∈ P.cell (P.index (X h ω)) :=
    (hnX h).mono fun _ hω => P.mem_index hω
  have hcY (h : H) : ∀ᵐ ω ∂μ h, Y h ω ∈ Q.cell (Q.index (Y h ω)) :=
    (hnY h).mono fun _ hω => Q.mem_index hω
  let D := ofLaws P.cell Q.cell P.index Q.index X Y μ
  have hD : D.Valid := ofLaws_valid _ _ _ _ _ _ _ hx hy P.measurable_index Q.measurable_index
    hiX hiY hcX hcY hmean hM
  refine ⟨hD, ?_, ?_, ?_⟩
  · intro h
    exact ⟨D.martingale_law hD h, D.price_nonnegative h hD P.nonnegative Q.nonnegative,
      D.integral_price_zero hD h, D.integral_price_one hD h⟩
  · intro h k hfirst hlast
    obtain ⟨hm, he, hn, hz⟩ := ofLaws_common_moments P.cell Q.cell P.index Q.index X Y μ h k
      (hx h) (hx k) (hy h) (hy k) P.measurable_index Q.measurable_index
      (hiY h) (hiY k) (hM h) (hM k) hfirst hlast
    exact D.marginal_measures_law_eq hD hm he hn hz
  · intro h p payoff hp
    exact (D.integral_payoff_law hD h p payoff hp).trans
      (ofLaws_integral_payoff P.cell Q.cell P.index Q.index X Y μ h (hx h) (hy h)
        P.measurable_index Q.measurable_index (hiX h) (hiY h) (hcX h) (hcY h) (hM h) p payoff hp).symm

end Compression

end DufetelleMath.MathematicalFinance.TwoTimeCellMoments
