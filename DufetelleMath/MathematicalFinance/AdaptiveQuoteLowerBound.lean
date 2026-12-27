/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-!
# A common quote box against every deterministic adaptive policy

A policy chooses the next instrument from all earlier replies, represented
by its continuation after each reply. A fixed full vector of bid–ask
intervals determines a path through the policy.
-/

namespace DufetelleMath.MathematicalFinance

/-- A deterministic marking policy with at most the indexed number of requests. -/
inductive QuotePolicy (I : Type*) : ℕ → Type _
  | stop {n} (mark : ℝ) : QuotePolicy I n
  | request {n} (instrument : I) (next : ℝ × ℝ → QuotePolicy I n) : QuotePolicy I (n + 1)

namespace QuotePolicy

variable {I : Type*} [DecidableEq I]

/-- The requests made on a full reply vector. The list records repeated requests. -/
def transcript (answers : I → ℝ × ℝ) : {n : ℕ} → QuotePolicy I n → List I
  | _, .stop _ => []
  | _, .request i next => i :: transcript answers (next (answers i))

/-- The mark on the branch induced by a full reply vector. -/
def mark (answers : I → ℝ × ℝ) : {n : ℕ} → QuotePolicy I n → ℝ
  | _, .stop value => value
  | _, .request i next => mark answers (next (answers i))

omit [DecidableEq I] in
theorem transcript_length_le (answers : I → ℝ × ℝ) {n : ℕ} (p : QuotePolicy I n) :
    (transcript answers p).length ≤ n := by
  induction p with
  | stop => simp [transcript]
  | request i next ih => exact Nat.succ_le_succ (ih (answers i))

private theorem exists_superset_card [Fintype I] (s : Finset I) (n : ℕ)
    (hs : s.card ≤ n) (hn : n ≤ Fintype.card I) : ∃ t : Finset I, s ⊆ t ∧ t.card = n := by
  have hpad : n - s.card ≤ (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]
    omega
  obtain ⟨padding, hsub, hc⟩ := Finset.exists_subset_card_eq hpad
  have disjoint : Disjoint s padding := Finset.disjoint_sdiff.mono_right hsub
  refine ⟨s ∪ padding, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint disjoint, hc]
  omega

variable {Model : Type*}

/-- Genuine replies have the declared width and contain the model's signal. -/
def ReplyCompatible (width : I → ℝ) (signal : Model → I → ℝ)
    (answer : I → ℝ × ℝ) (model : Model) (i : I) : Prop :=
  (answer i).2 - (answer i).1 ≤ width i ∧ signal model i ∈ Set.Icc (answer i).1 (answer i).2

/-- A marking guarantee is required for every compatible transcript and model. -/
def Guarantees (width : I → ℝ) (signal : Model → I → ℝ) (price : Model → ℝ)
    (tolerance : ℝ) {n : ℕ} (p : QuotePolicy I n) : Prop :=
  ∀ reply model, (∀ i ∈ p.transcript reply, ReplyCompatible width signal reply model i) →
    |price model - p.mark reply| ≤ tolerance

omit [DecidableEq I] in
/-- V13, Proposition 57.1. A fixed complete reply box with a separating
pair for every request set of size b defeats every deterministic budget-b
policy, including a policy with its random seed fixed. -/
theorem not_guarantees_of_common_box [Fintype I]
    (width : I → ℝ) (signal : Model → I → ℝ) (price : Model → ℝ)
    (τ : ℝ) (reply : I → ℝ × ℝ) {b : ℕ} (hb : b ≤ Fintype.card I)
    (hanchor : ∃ model, ∀ i, ReplyCompatible width signal reply model i)
    (hpair : ∀ A : Finset I, A.card = b → ∃ m₁ m₂,
      (∀ i ∈ A, signal m₁ i ∈ Set.Icc (reply i).1 (reply i).2 ∧
        signal m₂ i ∈ Set.Icc (reply i).1 (reply i).2) ∧ τ < |price m₁ - price m₂|)
    (p : QuotePolicy I b) : ¬ p.Guarantees width signal price (τ / 2) := by
  classical
  intro hguarantee
  let asked := (p.transcript reply).toFinset
  have hc : asked.card ≤ b := (List.toFinset_card_le _).trans (p.transcript_length_le reply)
  obtain ⟨A, hA, hsize⟩ := exists_superset_card asked b hc hb
  obtain ⟨anchor, ha⟩ := hanchor
  obtain ⟨m₁, m₂, hm, hgap⟩ := hpair A hsize
  have hc₁ : ∀ i ∈ p.transcript reply, ReplyCompatible width signal reply m₁ i :=
    fun i hi => ⟨(ha i).1, (hm i (hA (List.mem_toFinset.mpr hi))).1⟩
  have hc₂ : ∀ i ∈ p.transcript reply, ReplyCompatible width signal reply m₂ i :=
    fun i hi => ⟨(ha i).1, (hm i (hA (List.mem_toFinset.mpr hi))).2⟩
  have ht := abs_add_le (price m₁ - p.mark reply) (p.mark reply - price m₂)
  rw [sub_add_sub_cancel, abs_sub_comm (p.mark reply) (price m₂)] at ht
  linarith [hguarantee reply m₁ hc₁, hguarantee reply m₂ hc₂]

end QuotePolicy

end DufetelleMath.MathematicalFinance
