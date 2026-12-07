import DufetelleMath.MathematicalFinance.OneFixingMarket
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max

/-!
# Reuse of price-separated model pairs

The mixing factor of V13, Proposition 53.3, works in an ordered field.
Over the reals the proof uses convexity of the set of attainable signals
and prices. Over the rationals the same factor can be computed exactly.
-/

open Set

namespace DufetelleMath.MathematicalFinance.MarketInformation

section Scaling

variable {I R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def scaleCandidates (queries : Finset I) (width gap : I → R) : Finset R :=
  insert 1 ((queries.filter fun i => 0 < gap i).image fun i => width i / gap i)

/-- The largest admissible factor for symmetric mixing of this witness pair. -/
def witnessScale (queries : Finset I) (width gap : I → R) : R :=
  (scaleCandidates queries width gap).min' ⟨1, Finset.mem_insert_self _ _⟩

theorem witnessScale_nonneg (queries : Finset I) (width gap : I → R)
    (hw : ∀ i ∈ queries, 0 ≤ width i) : 0 ≤ witnessScale queries width gap := by
  apply Finset.le_min'
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact zero_le_one
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi, hgap⟩ := Finset.mem_filter.mp hi
    exact div_nonneg (hw i hi) hgap.le

omit [IsStrictOrderedRing R] in
theorem witnessScale_le_one (queries : Finset I) (width gap : I → R) :
    witnessScale queries width gap ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

/-- After mixing, every selected signal difference lies inside the promised width. -/
theorem witnessScale_mul_le (queries : Finset I) (width gap : I → R)
    (hw : ∀ i ∈ queries, 0 ≤ width i) {i : I} (hi : i ∈ queries) (hg : 0 ≤ gap i) :
    witnessScale queries width gap * gap i ≤ width i := by
  rcases hg.eq_or_lt with he | hp
  · simp [← he, hw i hi]
  · have hm : width i / gap i ∈ scaleCandidates queries width gap :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hp⟩))
    exact (le_div_iff₀ hp).mp (Finset.min'_le _ _ hm)

end Scaling

/-- Attainable signal and target-price vectors, with model mixtures represented by convex combinations. -/
abbrev ObservationProfile (I : Type*) := (I → ℝ) × ℝ

variable {I : Type*}

/-- Symmetrically mix the two physical models and reuse them as a lower witness
for any alternative request set. -/
theorem witness_bound (market : Set (ObservationProfile I)) (hc : Convex ℝ market)
    (queries : Finset I) (width : I → ℝ)
    (hw : ∀ i ∈ queries, 0 ≤ width i) (p q : market)
    (hu : BddAbove (range fun m : market => m.val.2))
    (hl : BddBelow (range fun m : market => m.val.2)) :
    witnessScale queries width (fun i => |p.val.1 i - q.val.1 i|) *
      |p.val.2 - q.val.2| ≤
      worstDiameter (queries : Set I) width (fun m : market => m.val.1) (fun m => m.val.2) := by
  let gap (i : I) := |p.val.1 i - q.val.1 i|
  let s := witnessScale queries width gap
  have hs₀ : 0 ≤ s := witnessScale_nonneg queries width gap hw
  have hs₁ : s ≤ 1 := witnessScale_le_one queries width gap
  let a := (1 + s) / 2
  let b := (1 - s) / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  let m : market := ⟨a • p.val + b • q.val, hc p.2 q.2 ha hb hab⟩
  let n : market := ⟨b • p.val + a • q.val, hc p.2 q.2 hb ha (by rw [add_comm]; exact hab)⟩
  have hd (i : I) : m.val.1 i - n.val.1 i = s * (p.val.1 i - q.val.1 i) := by
    change (a * p.val.1 i + b * q.val.1 i) - (b * p.val.1 i + a * q.val.1 i) = _
    dsimp [a, b]
    ring
  have hp : m.val.2 - n.val.2 = s * (p.val.2 - q.val.2) := by
    change (a * p.val.2 + b * q.val.2) - (b * p.val.2 + a * q.val.2) = _
    dsimp [a, b]
    ring
  have hsignal (i : I) (hi : i ∈ (queries : Set I)) : |m.val.1 i - n.val.1 i| ≤ width i := by
    rw [hd, abs_mul, abs_of_nonneg hs₀]
    exact witnessScale_mul_le queries width gap hw hi (abs_nonneg _)
  have hprice : |m.val.2 - n.val.2| = s * |p.val.2 - q.val.2| := by
    rw [hp, abs_mul, abs_of_nonneg hs₀]
  change s * |p.val.2 - q.val.2| ≤ _
  rw [← hprice]
  have hbounded := pairDifferences_bddAbove (queries := (queries : Set I))
    (width := width) (signal := fun m : market => m.val.1) hu hl
  rcases le_total n.val.2 m.val.2 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_csSup hbounded ⟨m, n, hsignal, rfl⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_csSup hbounded ⟨n, m, fun i hi => by rw [abs_sub_comm]; exact hsignal i hi, rfl⟩

/-- The nonadaptive width computed from all admissible measures equals the
one computed from their attainable observation and price vectors. -/
theorem oneFixing_worstDiameter_eq_profiles {K : Type*}
    (market : OneFixingMarket K) (queries : Set I) (candidate width : I → ℝ)
    (H : ℝ → ℝ) :
    worstDiameter queries width (fun μ : market.Law => fun i => market.putPrice μ (candidate i))
      (fun μ => market.price μ H) =
    worstDiameter queries width (fun m : market.profiles candidate H => m.val.1)
      (fun m => m.val.2) := by
  unfold worstDiameter
  congr 1
  ext d
  constructor
  · rintro ⟨μ, ν, hgap, hprice⟩
    exact ⟨⟨_, μ, rfl⟩, ⟨_, ν, rfl⟩, hgap, hprice⟩
  · rintro ⟨⟨p, μ, rfl⟩, ⟨q, ν, rfl⟩, hgap, hprice⟩
    exact ⟨μ, ν, hgap, hprice⟩

/-- Proposition 53.3 applied to physically admissible one-fixing laws.
The target payoff need only be measurable and bounded on the nonnegative axis. -/
theorem oneFixing_witness_bound {K : Type*} (market : OneFixingMarket K)
    (queries : Finset I) (candidate width : I → ℝ) (hw : ∀ i ∈ queries, 0 ≤ width i)
    (H : ℝ → ℝ) (hH : Measurable H) {C : ℝ} (hC : ∀ x, 0 ≤ x → |H x| ≤ C)
    (μ ν : market.Law) :
    witnessScale queries width (fun i => |market.putPrice μ (candidate i) -
      market.putPrice ν (candidate i)|) * |market.price μ H - market.price ν H| ≤
      worstDiameter (queries : Set I) width
        (fun m : market.Law => fun i => market.putPrice m (candidate i)) (fun m => market.price m H) := by
  rw [oneFixing_worstDiameter_eq_profiles]
  have hconv := market.convex_profiles candidate H
    (fun m => market.integrable_of_bounded m hH hC)
  have hb (m : market.profiles candidate H) : m.val.2 ∈ Icc (-C) C := by
    obtain ⟨x, ⟨m, rfl⟩⟩ := m
    exact market.price_bdd m hH hC
  have hu : BddAbove (range fun m : market.profiles candidate H => m.val.2) :=
    ⟨C, fun _ ⟨m, hm⟩ => hm ▸ (hb m).2⟩
  have hl : BddBelow (range fun m : market.profiles candidate H => m.val.2) :=
    ⟨-C, fun _ ⟨m, hm⟩ => hm ▸ (hb m).1⟩
  exact witness_bound _ hconv queries width hw ⟨_, μ, rfl⟩ ⟨_, ν, rfl⟩ hu hl

/-- Upper bounds for the chosen request set and lower bounds for every competitor
give a deterministic regret certificate. -/
theorem regret_le {Choice : Type*} [Nonempty Choice] (value lower : Choice → ℝ)
    (chosen : Choice) (upper : ℝ) (hupper : value chosen ≤ upper)
    (hlower : ∀ c, lower c ≤ value c) (hbdd : BddBelow (range lower)) :
    value chosen - sInf (range value) ≤ upper - sInf (range lower) := by
  have hmin : sInf (range lower) ≤ sInf (range value) := by
    apply le_csInf (range_nonempty value)
    rintro _ ⟨c, rfl⟩
    exact (csInf_le hbdd (mem_range_self c)).trans (hlower c)
  exact sub_le_sub hupper hmin

end DufetelleMath.MathematicalFinance.MarketInformation
