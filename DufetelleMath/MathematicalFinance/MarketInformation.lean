/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.AdaptiveQuoteLowerBound
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Worst compatible price diameter and minimax marking

This gives the information and decision part of V13, Theorem 53.1, for
arbitrary admissible models with bounded prices. At one fixing the models
are the admissible probability laws and the signals are put expectations.
The same result applies to two-fixing martingale laws and path signals.
-/

open Set

namespace DufetelleMath.MathematicalFinance.MarketInformation

variable {I Model : Type*}

abbrev Reply (I : Type*) := I → ℝ × ℝ

/-- Models compatible with the observed replies on the selected instruments. -/
def Compatible (queries : Set I) (width : I → ℝ) (signal : Model → I → ℝ)
    (reply : Reply I) (m : Model) : Prop :=
  ∀ i ∈ queries, QuotePolicy.ReplyCompatible width signal reply m i

/-- The set of target prices still possible after receipt of the quote box. -/
def prices (queries : Set I) (width : I → ℝ) (signal : Model → I → ℝ)
    (price : Model → ℝ) (reply : Reply I) : Set ℝ :=
  {p | ∃ m, Compatible queries width signal reply m ∧ price m = p}

/-- All signed price differences of pairs that can share a reply. -/
def pairDifferences (queries : Set I) (width : I → ℝ) (signal : Model → I → ℝ)
    (price : Model → ℝ) : Set ℝ :=
  {d | ∃ m n, (∀ i ∈ queries, |signal m i - signal n i| ≤ width i) ∧
    price m - price n = d}

/-- Worst post-observation diameter, expressed using two models. -/
noncomputable def worstDiameter (queries : Set I) (width : I → ℝ) (signal : Model → I → ℝ)
    (price : Model → ℝ) : ℝ :=
  sSup (pairDifferences queries width signal price)

/-- A pair can share a reply precisely when each needs at most the allowed width. -/
theorem exists_common_reply_iff (queries : Set I) (width : I → ℝ) (signal : Model → I → ℝ)
    (m n : Model) :
    (∃ reply, Compatible queries width signal reply m ∧ Compatible queries width signal reply n) ↔
      ∀ i ∈ queries, |signal m i - signal n i| ≤ width i := by
  constructor
  · rintro ⟨reply, hm, hn⟩ i hi
    have hm' := hm i hi
    have hn' := hn i hi
    exact (abs_le.mpr ⟨by linarith [hm'.2.1, hn'.2.2],
      by linarith [hm'.2.2, hn'.2.1]⟩ : |signal m i - signal n i| ≤ (reply i).2 - (reply i).1)
      |>.trans hm'.1
  · intro h
    let reply (i : I) := (min (signal m i) (signal n i), max (signal m i) (signal n i))
    have hw (i : I) (hi : i ∈ queries) : (reply i).2 - (reply i).1 ≤ width i := by
      change max (signal m i) (signal n i) - min (signal m i) (signal n i) ≤ width i
      rw [max_sub_min_eq_abs, abs_sub_comm]
      exact h i hi
    exact ⟨reply, fun i hi => ⟨hw i hi, min_le_left _ _, le_max_left _ _⟩,
      fun i hi => ⟨hw i hi, min_le_right _ _, le_max_right _ _⟩⟩

private theorem prices_subset_range {queries : Set I} {width : I → ℝ} {signal : Model → I → ℝ}
    {price : Model → ℝ} {reply : Reply I} : prices queries width signal price reply ⊆ range price :=
  fun _ ⟨m, _, hm⟩ => ⟨m, hm⟩

theorem pairDifferences_bddAbove {queries : Set I} {width : I → ℝ}
    {signal : Model → I → ℝ} {price : Model → ℝ}
    (hu : BddAbove (range price)) (hl : BddBelow (range price)) :
    BddAbove (pairDifferences queries width signal price) := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := hl
  refine ⟨u - l, ?_⟩
  rintro _ ⟨m, n, _, rfl⟩
  exact sub_le_sub (hu (mem_range_self m)) (hl (mem_range_self n))

private theorem pairDifferences_nonempty {queries : Set I} {width : I → ℝ}
    {signal : Model → I → ℝ} {price : Model → ℝ}
    [Nonempty Model] (hw : ∀ i ∈ queries, 0 ≤ width i) :
    (pairDifferences queries width signal price).Nonempty := by
  obtain ⟨m⟩ := ‹Nonempty Model›
  exact ⟨0, m, m, fun i hi => by simpa using hw i hi, sub_self _⟩

/-- Each feasible reply box has diameter at most the two-model worst diameter. -/
theorem box_diameter_le {queries : Set I} {width : I → ℝ} {signal : Model → I → ℝ}
    {price : Model → ℝ} {reply : Reply I} (hne : (prices queries width signal price reply).Nonempty)
    (hu : BddAbove (range price)) (hl : BddBelow (range price)) :
    let S := prices queries width signal price reply
    sSup S - sInf S ≤ worstDiameter queries width signal price := by
  let W := worstDiameter queries width signal price
  let S := prices queries width signal price reply
  have hpair := pairDifferences_bddAbove (queries := queries) (width := width) (signal := signal) hu hl
  have hp (u : ℝ) (hup : u ∈ S) : u - W ≤ sInf S := by
    apply le_csInf hne
    rintro v ⟨n, hn, rfl⟩
    obtain ⟨m, hm, rfl⟩ := hup
    have hwitness : price m - price n ∈ pairDifferences queries width signal price :=
      ⟨m, n, (exists_common_reply_iff queries width signal m n).mp ⟨reply, hm, hn⟩, rfl⟩
    have hw' : price m - price n ≤ W := le_csSup hpair hwitness
    linarith only [hw']
  have hbound : sSup S ≤ W + sInf S := csSup_le hne fun u hup => by linarith [hp u hup]
  exact sub_le_iff_le_add.mpr hbound

/-- The two-model supremum equals the worst observed-box diameter. -/
theorem worstDiameter_eq_supremum_boxes [Nonempty Model] (queries : Set I) (width : I → ℝ)
    (signal : Model → I → ℝ) (price : Model → ℝ)
    (hw : ∀ i ∈ queries, 0 ≤ width i)
    (hu : BddAbove (range price)) (hl : BddBelow (range price)) :
    worstDiameter queries width signal price =
      sSup {d : ℝ | ∃ reply, let S := prices queries width signal price reply
        S.Nonempty ∧ sSup S - sInf S = d} := by
  let W := worstDiameter queries width signal price
  let D := {d : ℝ | ∃ reply, let S := prices queries width signal price reply
    S.Nonempty ∧ sSup S - sInf S = d}
  have hpair := pairDifferences_bddAbove (queries := queries) (width := width) (signal := signal) hu hl
  have hd : W ∈ upperBounds D := by
    rintro _ ⟨reply, hne, rfl⟩
    exact box_diameter_le hne hu hl
  have hbounded : BddAbove D := ⟨W, hd⟩
  have hDne : D.Nonempty := by
    obtain ⟨m⟩ := ‹Nonempty Model›
    let reply (i : I) := (signal m i, signal m i)
    have hm : Compatible queries width signal reply m := fun i hi =>
      ⟨by simpa [reply] using hw i hi, le_rfl, le_rfl⟩
    exact ⟨_, reply, ⟨price m, m, hm, rfl⟩, rfl⟩
  apply le_antisymm
  · apply csSup_le (pairDifferences_nonempty hw)
    rintro _ ⟨m, n, hmn, rfl⟩
    obtain ⟨reply, hm, hn⟩ := (exists_common_reply_iff queries width signal m n).mpr hmn
    let S := prices queries width signal price reply
    have hm' : price m ∈ S := ⟨m, hm, rfl⟩
    have hn' : price n ∈ S := ⟨n, hn, rfl⟩
    have hd' : sSup S - sInf S ∈ D := ⟨reply, ⟨_, hm'⟩, rfl⟩
    exact (sub_le_sub (le_csSup (hu.mono prices_subset_range) hm')
      (csInf_le (hl.mono prices_subset_range) hn')).trans (le_csSup hbounded hd')
  · exact csSup_le hDne hd

/-- The midpoint of the conditional extrema, on every realizable quote box. -/
noncomputable def midpoint (queries : Set I) (width : I → ℝ) (signal : Model → I → ℝ)
    (price : Model → ℝ) (reply : Reply I) : ℝ :=
  (sInf (prices queries width signal price reply) + sSup (prices queries width signal price reply)) / 2

/-- Uniform error over all feasible observations and compatible models. -/
def UniformError (queries : Set I) (width : I → ℝ) (signal : Model → I → ℝ) (price : Model → ℝ)
    (mark : Reply I → ℝ) (tolerance : ℝ) : Prop :=
  ∀ reply m, Compatible queries width signal reply m → |price m - mark reply| ≤ tolerance

/-- The midpoint attains the optimal uniform absolute-error guarantee. -/
theorem midpoint_minimax [Nonempty Model] (queries : Set I) (width : I → ℝ)
    (signal : Model → I → ℝ) (price : Model → ℝ)
    (hw : ∀ i ∈ queries, 0 ≤ width i)
    (hu : BddAbove (range price)) (hl : BddBelow (range price)) :
    UniformError queries width signal price (midpoint queries width signal price)
      (worstDiameter queries width signal price / 2) ∧
    ∀ mark ρ, UniformError queries width signal price mark ρ →
      worstDiameter queries width signal price / 2 ≤ ρ := by
  constructor
  · intro reply m hm
    let S := prices queries width signal price reply
    have hmem : price m ∈ S := ⟨m, hm, rfl⟩
    have hoff : sSup S - sInf S ≤ worstDiameter queries width signal price :=
      box_diameter_le ⟨_, hmem⟩ hu hl
    have hlow := csInf_le (hl.mono prices_subset_range) hmem
    have hhigh := le_csSup (hu.mono prices_subset_range) hmem
    change |price m - (sInf S + sSup S) / 2| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · intro mark ρ hmark
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply csSup_le (pairDifferences_nonempty hw)
    rintro _ ⟨m, n, hmn, rfl⟩
    obtain ⟨reply, hm, hn⟩ := (exists_common_reply_iff queries width signal m n).mpr hmn
    have h₁ := (abs_le.mp (hmark reply m hm)).2
    have h₂ := (abs_le.mp (hmark reply n hn)).1
    linarith

/-- Adding queries or narrowing the promised widths can only reduce the worst diameter. -/
theorem worstDiameter_mono_information [Nonempty Model] {queries more : Set I}
    {width narrower : I → ℝ} {signal : Model → I → ℝ} {price : Model → ℝ}
    (hsub : queries ⊆ more) (hnarrow : ∀ i ∈ queries, narrower i ≤ width i)
    (hpos : ∀ i ∈ more, 0 ≤ narrower i)
    (hu : BddAbove (range price)) (hl : BddBelow (range price)) :
    worstDiameter more narrower signal price ≤ worstDiameter queries width signal price := by
  apply csSup_le_csSup (pairDifferences_bddAbove hu hl) (pairDifferences_nonempty hpos)
  rintro _ ⟨m, n, hpair, rfl⟩
  exact ⟨m, n, fun i hi => (hpair i (hsub hi)).trans (hnarrow i hi), rfl⟩

/-- A nonadaptive choice works exactly when it separates every pair whose
absolute price difference exceeds the target diameter. -/
theorem worstDiameter_le_iff_separates [Nonempty Model] {queries : Set I}
    {width : I → ℝ} {signal : Model → I → ℝ} {price : Model → ℝ} {τ : ℝ}
    (hw : ∀ i ∈ queries, 0 ≤ width i)
    (hu : BddAbove (range price)) (hl : BddBelow (range price)) :
    worstDiameter queries width signal price ≤ τ ↔
      ∀ m n, τ < |price m - price n| → ∃ i ∈ queries, width i < |signal m i - signal n i| := by
  constructor
  · intro h m n hgap
    by_contra hsep
    have hc (i : I) (hi : i ∈ queries) : |signal m i - signal n i| ≤ width i :=
      le_of_not_gt fun hlt => hsep ⟨i, hi, hlt⟩
    have hd₁ : price m - price n ∈ pairDifferences queries width signal price := ⟨m, n, hc, rfl⟩
    have hd₂ : price n - price m ∈ pairDifferences queries width signal price :=
      ⟨n, m, fun i hi => by rw [abs_sub_comm]; exact hc i hi, rfl⟩
    have hu' := pairDifferences_bddAbove (queries := queries) (width := width) (signal := signal) hu hl
    have h₁ := (le_csSup hu' hd₁).trans h
    have h₂ := (le_csSup hu' hd₂).trans h
    have habs : |price m - price n| ≤ τ := abs_le.mpr ⟨by linarith, h₁⟩
    exact (not_lt_of_ge habs) hgap
  · intro h
    apply csSup_le (pairDifferences_nonempty hw)
    rintro _ ⟨m, n, hc, rfl⟩
    by_contra hh
    obtain ⟨i, hi, hsep⟩ := h m n ((lt_of_not_ge hh).trans_le (le_abs_self _))
    exact (not_lt_of_ge (hc i hi)) hsep

end DufetelleMath.MathematicalFinance.MarketInformation
