import DufetelleMath.MathematicalFinance.OneFixingClosedProgram
import Mathlib.Analysis.Convex.Topology

/-! Compactness and equality of the closed and physical values in V13, Lemma 53.2. -/

open MeasureTheory Set
open scoped BigOperators Topology

namespace DufetelleMath.MathematicalFinance.OneFixingClosedProgram

open DufetelleMath.MeasureTheory DufetelleMath.Optimization DufetelleMath.Probability OneFixingOuterColumns

variable {I K S : Type*} [Fintype I] [Fintype S] (D : OneFixingClosedProgram I K S)

local notation "Columns" => I ⊕ (I × Bool)
local notation "Vector" => Columns → ℝ

private theorem continuous_dot (row : Columns → ℝ) : Continuous (dot row) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

omit [Fintype I] [Fintype S] in
private theorem normalized_mass_nonnegative {w : Vector} (h : ∀ c, 0 ≤ w c) (c : Columns) :
    0 ≤ probabilityMass D.partition w c := by
  rcases c with i | ⟨i, b⟩
  · exact h _
  · apply mul_nonneg _ (h _)
    unfold HalfOpenCell.columnMass
    split <;> norm_num

omit [Fintype S] in
private theorem isClosed_feasible : IsClosed {w : Vector | D.Feasible w} := by
  let mass : Columns → ℝ
    | .inl _ => 1
    | .inr (i, b) => (D.partition.cell i).columnMass b
  have he (w : Vector) : (∑ c, probabilityMass D.partition w c) = dot mass w := by
    unfold dot
    apply Finset.sum_congr rfl
    rintro (i | ⟨i, b⟩) _ <;> simp [probabilityMass, mass]
  have hs : {w : Vector | D.Feasible w} =
      (⋂ c, {w | 0 ≤ w c}) ∩ (dot mass ⁻¹' {1}) ∩
        (dot ((underlyingPieces D.partition).columnValue D.partition) ⁻¹' {D.market.forward}) ∩
          ⋂ k, (D.closedPrice (D.put k)) ⁻¹' Icc (D.lower k) (D.upper k) := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff,
      mem_Icc, Feasible, IsFiniteProbabilityMass, he]
    constructor
    · rintro ⟨h0, ⟨_, hm⟩, hF, hk⟩
      exact ⟨⟨⟨h0, hm⟩, hF⟩, hk⟩
    · rintro ⟨⟨⟨h0, hm⟩, hF⟩, hk⟩
      exact ⟨h0, ⟨normalized_mass_nonnegative D h0, hm⟩, hF, hk⟩
  rw [hs]
  exact (((isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)).inter
    (isClosed_singleton.preimage (continuous_dot mass))).inter
      (isClosed_singleton.preimage (continuous_dot _))).inter
    (isClosed_iInter fun k => isClosed_Icc.preimage (continuous_dot _))

omit [Fintype I] [Fintype S] in
private theorem underlying_column_nonnegative (c : Columns) :
    0 ≤ (underlyingPieces D.partition).columnValue D.partition c := by
  rcases c with i | ⟨i, b⟩
  · exact D.partition.nonnegative i
  · cases b
    · simpa [underlyingPieces, OneFixingAffinePieces.columnValue, HalfOpenCell.columnMoment]
        using D.partition.nonnegative i
    · cases h : (D.partition.cell i).upper with
      | none =>
        norm_num [underlyingPieces, OneFixingAffinePieces.columnValue, HalfOpenCell.columnMoment, h]
      | some u =>
        have hu := (D.partition.cell i).lower_lt_upper u (by simp [h])
        simpa [underlyingPieces, OneFixingAffinePieces.columnValue, HalfOpenCell.columnMoment, h]
          using (D.partition.nonnegative i).trans hu.le

omit [Fintype S] in
private theorem feasible_bounded {w : Vector} (hw : D.Feasible w) (c : Columns) :
    w c ≤ max 1 D.market.forward := by
  have hm := Finset.single_le_sum (fun j _ => hw.2.1.1 j) (Finset.mem_univ c)
  have hmass : probabilityMass D.partition w c ≤ 1 := hm.trans_eq hw.2.1.2
  have hf : (underlyingPieces D.partition).columnValue D.partition c * w c ≤ D.market.forward :=
    (Finset.single_le_sum (fun j _ => mul_nonneg (underlying_column_nonnegative D j) (hw.1 j))
      (Finset.mem_univ c)).trans_eq hw.2.2.1
  rcases c with i | ⟨i, b⟩
  · exact hmass.trans (le_max_left _ _)
  · cases b
    · apply le_max_of_le_left
      simpa [probabilityMass, HalfOpenCell.columnMass] using hmass
    · cases h : (D.partition.cell i).upper with
      | none =>
        apply le_max_of_le_right
        simpa [underlyingPieces, OneFixingAffinePieces.columnValue, HalfOpenCell.columnMoment, h] using hf
      | some u =>
        apply le_max_of_le_left
        simpa [probabilityMass, HalfOpenCell.columnMass, h] using hmass

omit [Fintype S] in
private theorem isCompact_feasible : IsCompact {w : Vector | D.Feasible w} :=
  (isCompact_Icc (a := (0 : Vector)) (b := fun _ => max 1 D.market.forward)).of_isClosed_subset
    (isClosed_feasible D) (fun _ hw => ⟨hw.1, feasible_bounded D hw⟩)

omit [Fintype S] in
private theorem isCompact_pair : IsCompact {p : Vector × Vector | D.ClosedPair p.1 p.2} := by
  let F : Set Vector := {w | D.Feasible w}
  let W (j : S) (p : Vector × Vector) : ℝ :=
    |D.closedPrice (D.signal j) p.1 - D.closedPrice (D.signal j) p.2|
  have he : {p : Vector × Vector | D.ClosedPair p.1 p.2} =
      (F ×ˢ F) ∩ ⋂ j, {p | W j p ≤ D.width j} := by
    ext p
    simp [F, W, ClosedPair, and_assoc]
  rw [he]
  refine ((isCompact_feasible D).prod (isCompact_feasible D)).inter_right (isClosed_iInter fun j => ?_)
  have hf : Continuous (W j) := by
    exact ((continuous_dot _).comp continuous_fst |>.sub
      ((continuous_dot _).comp continuous_snd)).abs
  exact isClosed_le hf continuous_const

variable [Fintype K]

/-- The maximum of the finite closed program is the supremum of the true
admissible paired prices, including when a lateral value is unattained.
This is the continuous-law assertion of V13, Lemma 53.2. -/
theorem exists_closed_max_isLUB_physical (a : D.Anchor) :
    let V := {z : ℝ | ∃ lo hi : D.market.Law, D.PhysicalPair lo hi ∧
      D.market.price lo D.target.payoff - D.market.price hi D.target.payoff = z}
    ∃ w v, D.ClosedPair w v ∧
      (∀ w' v', D.ClosedPair w' v' →
        D.closedPrice D.target w' - D.closedPrice D.target v' ≤
          D.closedPrice D.target w - D.closedPrice D.target v) ∧
      IsLUB V (D.closedPrice D.target w - D.closedPrice D.target v) := by
  dsimp only
  let C : Set (Vector × Vector) := {p | D.ClosedPair p.1 p.2}
  let obj (p : Vector × Vector) := D.closedPrice D.target p.1 - D.closedPrice D.target p.2
  let w0 := weights D.partition (a.law.val : Measure ℝ)
  have hw0 := D.feasible_of_law a.law
  have hn : C.Nonempty := ⟨(w0, w0), hw0, hw0, fun j => by simpa using (D.width_pos j).le⟩
  have hf : Continuous obj := ((continuous_dot _).comp continuous_fst).sub
    ((continuous_dot _).comp continuous_snd)
  obtain ⟨p, hp, hm⟩ := (isCompact_pair D).exists_isMaxOn hn hf.continuousOn
  refine ⟨p.1, p.2, hp, fun w v h => hm (show (w, v) ∈ C from h), ?_, ?_⟩
  · rintro _ ⟨lo, hi, hh, rfl⟩
    let wl := weights D.partition (lo.val : Measure ℝ)
    let wh := weights D.partition (hi.val : Measure ℝ)
    have hcl : (wl, wh) ∈ C := by
      refine ⟨D.feasible_of_law lo, D.feasible_of_law hi, fun j => ?_⟩
      rw [D.closedPrice_of_law, D.closedPrice_of_law]
      exact hh j
    have hu := hm hcl
    dsimp [obj] at hu
    rwa [D.closedPrice_of_law, D.closedPrice_of_law] at hu
  · intro b hb
    by_contra! hlt
    obtain ⟨lo, hi, hh, hclose⟩ := D.exists_physicalPair_close a hp (sub_pos.mpr hlt)
    have hbound := hb ⟨lo, hi, hh, rfl⟩
    have he := (abs_lt.mp hclose).1
    linarith

end DufetelleMath.MathematicalFinance.OneFixingClosedProgram
