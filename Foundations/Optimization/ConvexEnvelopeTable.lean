import Foundations.Optimization.ConvexEnvelope
import Foundations.MeasureTheory.RationalCutGrid

/-! Simultaneous width guarantees for a finite sequence of convex envelope segments. -/

open Set

namespace DufetelleMath.Optimization.ConvexEnvelope

open DufetelleMath.MeasureTheory

/-- An ordered table of exterior node bounds and interior affine witnesses.
`n + 1` is the number of segments, so the table is nonempty. -/
structure Table (n : ℕ) where
  grid : RationalCutGrid (n + 1)
  upper : Fin (n + 2) → ℚ
  lower : Fin (n + 2) → AffineLine ℚ

namespace Table

variable {n : ℕ} (T : Table n)

/-- The two neighboring witnesses and exterior endpoints on a table segment. -/
def segment (i : Fin (n + 1)) : SegmentCertificate where
  left := T.grid.cut i.castSucc
  right := T.grid.cut i.succ
  upperLeft := T.upper i.castSucc
  upperRight := T.upper i.succ
  lowerLeft := T.lower i.castSucc
  lowerRight := T.lower i.succ

/-- Check the width tolerance simultaneously on all table segments. -/
def verifyWidth (ε : ℚ) : Bool := decide (∀ i, (T.segment i).verifyWidth ε = true)

theorem exists_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ)) :
    ∃ i, t ∈ Icc ((T.segment i).left : ℝ) ((T.segment i).right : ℝ) := by
  have hmem : t ∈ (T.grid.cell (T.grid.partition.index t)).toReal := T.grid.partition.mem_index ht.1
  generalize he : T.grid.partition.index t = j at hmem
  clear he
  have hl : (T.grid.cut j : ℝ) ≤ t := hmem.1
  cases j using Fin.lastCases with
  | last =>
    have he := le_antisymm ht.2 hl
    refine ⟨Fin.last n, ?_⟩
    change t ∈ Icc (T.grid.cut (Fin.last n).castSucc : ℝ) (T.grid.cut (Fin.last n).succ : ℝ)
    have hs : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    rw [hs, he]
    exact ⟨Rat.cast_le.mpr (T.grid.increasing.monotone (Fin.le_last _)), le_rfl⟩
  | cast i =>
    have hnext : (i.castSucc : Fin (n + 2)).val + 1 < n + 2 := Nat.succ_lt_succ i.isLt
    have he : (⟨(i.castSucc : Fin (n + 2)).val + 1, hnext⟩ : Fin (n + 2)) = i.succ := rfl
    have hb : (T.grid.cell i.castSucc).upper = some (T.grid.cut i.succ) := by
      change (if h : (i.castSucc : Fin (n + 2)).val + 1 < n + 2 then
        some (T.grid.cut ⟨i.castSucc.val + 1, h⟩) else none) = _
      rw [dite_eq_left hnext, he]
    have hu : (T.grid.cut i.succ : ℝ) ∈ (T.grid.cell i.castSucc).toReal.upper := by
      simp [HalfOpenCell.toReal, hb]
    exact ⟨i, hl, (hmem.2 _ hu).le⟩

/-- Over the entire real table interval a segment encloses the price function
and the midpoint has half the certified width as error. -/
theorem verifyWidth_sound (ε : ℚ) (h : T.verifyWidth ε = true) {V : ℝ → ℝ}
    (hV : ConvexOn ℝ (Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ)) V)
    (hupper : ∀ i, V (T.grid.cut i : ℝ) ≤ (T.upper i : ℝ))
    (hlower : ∀ i t, t ∈ Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ) →
      (T.lower i).toReal.eval t ≤ V t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ)) :
    ∃ i, let s := T.segment i
      t ∈ Icc (s.left : ℝ) (s.right : ℝ) ∧
      |V t - (s.upper.toReal.eval t + max (s.lowerLeft.toReal.eval t) (s.lowerRight.toReal.eval t)) / 2| ≤
        (ε : ℝ) / 2 := by
  obtain ⟨i, hi⟩ := T.exists_segment ht
  have htests : ∀ i, (T.segment i).verifyWidth ε = true := of_decide_eq_true h
  have hleft : 0 ≤ ((T.segment i).left : ℝ) := T.grid.partition.nonnegative i.castSucc
  have hright : ((T.segment i).right : ℝ) ≤ (T.grid.cut (Fin.last (n + 1)) : ℝ) :=
    Rat.cast_le.mpr (T.grid.increasing.monotone (Fin.le_last _))
  have hsub : Icc ((T.segment i).left : ℝ) ((T.segment i).right : ℝ) ⊆
      Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ) := Icc_subset_Icc hleft hright
  exact ⟨i, hi, SegmentCertificate.verifyWidth_mark_sound (htests i)
    (hV.subset hsub (convex_Icc _ _)) (hupper i.castSucc) (hupper i.succ)
    (fun s hs => hlower i.castSucc s (hsub hs)) (fun s hs => hlower i.succ s (hsub hs)) hi⟩

/-- Find a segment for an exact rational parameter. Exactly shared endpoints
may use either adjacent segment. -/
def segmentAt (t : ℚ) : Option (Fin (n + 1)) :=
  (List.finRange _).find? fun i => decide ((T.segment i).left ≤ t ∧ t ≤ (T.segment i).right)

/-- Interpolate the accepted envelope and return its exact rational midpoint. -/
def mark (t : ℚ) : Option ℚ := (T.segmentAt t).map fun i =>
  let s := T.segment i
  (s.upper.eval t + max (s.lowerLeft.eval t) (s.lowerRight.eval t)) / 2

/-- Every rational coupon in the table has a defined online mark. -/
theorem mark_exists {t : ℚ} (ht : t ∈ Icc 0 (T.grid.cut (Fin.last (n + 1)))) : (T.mark t).isSome := by
  have htR : (t : ℝ) ∈ Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ) :=
    ⟨Rat.cast_nonneg.mpr ht.1, Rat.cast_le.mpr ht.2⟩
  obtain ⟨i, hi⟩ := T.exists_segment htR
  simp only [mark, Option.isSome_map, segmentAt, List.find?_isSome, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨i, Rat.cast_le.mp hi.1, Rat.cast_le.mp hi.2⟩

/-- The selected online mark obeys the same half-width guarantee. -/
theorem mark_sound (ε : ℚ) (h : T.verifyWidth ε = true) {V : ℝ → ℝ}
    (hV : ConvexOn ℝ (Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ)) V)
    (hupper : ∀ i, V (T.grid.cut i : ℝ) ≤ (T.upper i : ℝ))
    (hlower : ∀ i t, t ∈ Icc (0 : ℝ) (T.grid.cut (Fin.last (n + 1)) : ℝ) →
      (T.lower i).toReal.eval t ≤ V t)
    {t z : ℚ} (hz : T.mark t = some z) : |V (t : ℝ) - (z : ℝ)| ≤ (ε : ℝ) / 2 := by
  unfold mark at hz
  cases hi : T.segmentAt t with
  | none => simp [hi] at hz
  | some i =>
    have hi' := hi
    unfold segmentAt at hi'
    have hp : (T.segment i).left ≤ t ∧ t ≤ (T.segment i).right :=
      of_decide_eq_true (List.find?_some
        (p := fun j => decide ((T.segment j).left ≤ t ∧ t ≤ (T.segment j).right)) hi')
    have hm : (t : ℝ) ∈ Icc ((T.segment i).left : ℝ) ((T.segment i).right : ℝ) :=
      ⟨Rat.cast_le.mpr hp.1, Rat.cast_le.mpr hp.2⟩
    have htests : ∀ i, (T.segment i).verifyWidth ε = true := of_decide_eq_true h
    have hl : 0 ≤ ((T.segment i).left : ℝ) := T.grid.partition.nonnegative i.castSucc
    have hr : ((T.segment i).right : ℝ) ≤ (T.grid.cut (Fin.last (n + 1)) : ℝ) :=
      Rat.cast_le.mpr (T.grid.increasing.monotone (Fin.le_last _))
    have hsub := Icc_subset_Icc hl hr
    have hb := SegmentCertificate.verifyWidth_mark_sound (htests i)
      (hV.subset hsub (convex_Icc _ _)) (hupper i.castSucc) (hupper i.succ)
      (fun s hs => hlower i.castSucc s (hsub hs)) (fun s hs => hlower i.succ s (hsub hs)) hm
    simp only [hi, Option.map_some, Option.some.injEq] at hz
    rw [← hz]
    simpa [Rat.cast_max, ← AffineLine.eval_toReal_cast] using hb

end Table

/-- The upper envelope of a family of affine real functions. -/
noncomputable def familyValue {M : Type*} (line : M → AffineLine ℝ) (t : ℝ) : ℝ :=
  sSup (range fun m => (line m).eval t)

/-- Affine values at two endpoints control the whole interval. -/
theorem bound_family_between {M : Type*} (line : M → AffineLine ℝ) {a b U V t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b)
    (hleft : ∀ m, (line m).eval a ≤ U) (hright : ∀ m, (line m).eval b ≤ V) :
    ∀ m, (line m).eval t ≤ secant a b U V t := by
  intro m
  let wa := (b - t) / (b - a)
  let wb := (t - a) / (b - a)
  have ha : 0 ≤ wa := div_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab.le)
  have hb : 0 ≤ wb := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
  have hw : wa + wb = 1 := by
    change (b - t) / (b - a) + (t - a) / (b - a) = 1
    rw [← add_div, show b - t + (t - a) = b - a by ring, div_self (sub_ne_zero.mpr hab.ne')]
  have hwt : wa * a + wb * b = t := by
    dsimp [wa, wb]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  calc
    (line m).eval t = wa * (line m).eval a + wb * (line m).eval b := by
      unfold AffineLine.eval
      linear_combination -(line m).slope * hwt - (line m).intercept * hw
    _ ≤ wa * U + wb * V := add_le_add (mul_le_mul_of_nonneg_left (hleft m) ha)
      (mul_le_mul_of_nonneg_left (hright m) hb)
    _ = _ := by simp [wa, wb, secant, add_div, div_mul_eq_mul_div]

/-- Bounded affine families give convex value functions on any convex parameter domain. -/
theorem familyValue_convex {M : Type*} [Nonempty M] (line : M → AffineLine ℝ)
    {D : Set ℝ} (hD : Convex ℝ D) (hb : ∀ t ∈ D, BddAbove (range fun m => (line m).eval t)) :
    ConvexOn ℝ D (familyValue line) := by
  refine ⟨hD, fun x hx y hy a b ha hb' hab => ?_⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨m, rfl⟩
  have hvx := le_csSup (hb x hx) (mem_range_self m)
  have hvy := le_csSup (hb y hy) (mem_range_self m)
  change (line m).eval (a * x + b * y) ≤ a * familyValue line x + b * familyValue line y
  have he : (line m).eval (a * x + b * y) = a * (line m).eval x + b * (line m).eval y := by
    unfold AffineLine.eval
    linear_combination -(line m).intercept * hab
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left hvx ha) (mul_le_mul_of_nonneg_left hvy hb')

end DufetelleMath.Optimization.ConvexEnvelope
