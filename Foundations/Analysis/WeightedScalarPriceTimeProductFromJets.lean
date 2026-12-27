/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeProduct
import Foundations.Analysis.WeightedScalarPriceTimeCoordinates

/-! Read the weak jet coordinates for multiplication in the mixed scalar price space. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
variable {T : ℝ} (hT : 0 ≤ T)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "E" => (Lp ℝ 2 μ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "P" => C(Θ,E)
local notation "Q" => (Lp E 2 τ : Type)
local notation "X[" s "]" => weightedScalarPriceTimeJet hw hp hT s

private def extendFin {Y : Type*} [Zero Y] {n : ℕ} (u : Fin n → Y) (i : ℕ) : Y :=
  if h : i < n then u ⟨i,h⟩ else 0

private theorem extendFin_apply {Y : Type*} [Zero Y] {n i : ℕ} (u : Fin n → Y) (h : i < n) :
    extendFin u i = u ⟨i,h⟩ := dite_eq_left h

/-- The measured and strong derivatives of a scalar state give natural
indexed coordinates with the same bound as the original state. -/
noncomputable def weightedScalarPriceTimeJet_traceSeq (s : ℕ) (u : X[s]) : ℕ → P :=
  extendFin (weightedScalarPriceTimeJet_trace hw hp hT s u)

/-- The square-time sequence contains one more order than the strong trace sequence. -/
noncomputable def weightedScalarPriceTimeJet_bochnerSeq (s : ℕ) (u : X[s]) : ℕ → Q :=
  extendFin (weightedScalarPriceTimeJet_bochner hw hp hT s u)

private theorem traceSeq_eq {s i : ℕ} (u : X[s]) (hi : i ≤ s) :
    weightedScalarPriceTimeJet_traceSeq hw hp hT s u i =
      weightedScalarPriceTimeJet_trace hw hp hT s u ⟨i,Nat.lt_succ_iff.mpr hi⟩ :=
  extendFin_apply _ _

private theorem bochnerSeq_eq {s i : ℕ} (u : X[s]) (hi : i ≤ s+1) :
    weightedScalarPriceTimeJet_bochnerSeq hw hp hT s u i =
      weightedScalarPriceTimeJet_bochner hw hp hT s u ⟨i,Nat.lt_succ_iff.mpr hi⟩ :=
  extendFin_apply _ _

private theorem traceSeq_weakTest {s i : ℕ} (u : X[s]) (hi : i < s) (t : Θ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, weightedScalarPriceTimeJet_traceSeq hw hp hT s u (i+1) t x*φ x) =
      -(∫ x, weightedScalarPriceTimeJet_traceSeq hw hp hT s u i t x*deriv φ x) := by
  rw [traceSeq_eq hw hp hT u (Nat.succ_le_of_lt hi),traceSeq_eq hw hp hT u hi.le]
  exact weightedScalarPriceTimeJet_trace_weakTest hw hp hT s u t ⟨i,hi⟩ φ hφ hφC

private theorem bochnerSeq_weakTest {s : ℕ} (u : X[s]) :
    ∀ᵐ t ∂τ, ∀ i < s+1, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, weightedScalarPriceTimeJet_bochnerSeq hw hp hT s u (i+1) t x*φ x) =
        -(∫ x, weightedScalarPriceTimeJet_bochnerSeq hw hp hT s u i t x*deriv φ x) := by
  filter_upwards [weightedScalarPriceTimeJet_bochner_weakTest hw hp hT s u] with t ht
  intro i hi φ hφ hφC
  rw [bochnerSeq_eq hw hp hT u (Nat.succ_le_of_lt hi),bochnerSeq_eq hw hp hT u hi.le]
  exact ht ⟨i,hi⟩ φ hφ hφC

/-- Multiplication stays in the weighted scalar graph, with the mixed norm
bound controlled by the original jets and their lower-order multipliers. -/
theorem exists_weightedScalarPriceTimeJet_mul {s : ℕ} (hs : 2 ≤ s) (u v : X[s])
    (a b : ℕ → Θ → A) {B C : ℝ} (hB : ‖u‖ ≤ B) (hC : ‖v‖ ≤ C)
    (haB : ∀ i t, ‖a i t‖ ≤ B) (hbB : ∀ i t, ‖b i t‖ ≤ C)
    (haCont : ∀ i x, Continuous (fun t => a i t x)) (hbCont : ∀ i x, Continuous (fun t => b i t x))
    (ha : ∀ (i : Fin s) t, a i t =ᵐ[μ] (u.val.1 t).val i.castSucc)
    (hb : ∀ (i : Fin s) t, b i t =ᵐ[μ] (v.val.1 t).val i.castSucc) :
    ∃ z : X[s], ‖z‖ ≤ (s+2 : ℝ)*((2 : ℝ)^(s+1)*(B*C)) ∧
      ∀ t, ((z.val.1 t).val 0 : ℝ → ℝ) =ᵐ[μ] fun x => (u.val.1 t).val 0 x*(v.val.1 t).val 0 x := by
  let tu := weightedScalarPriceTimeJet_traceSeq hw hp hT s u
  let tv := weightedScalarPriceTimeJet_traceSeq hw hp hT s v
  let U := weightedScalarPriceTimeJet_bochnerSeq hw hp hT s u
  let V := weightedScalarPriceTimeJet_bochnerSeq hw hp hT s v
  have traceNorm (z : X[s]) (i : ℕ) (hi : i ≤ s) : ‖weightedScalarPriceTimeJet_traceSeq hw hp hT s z i‖ ≤ ‖z‖ :=
    (congrArg norm (traceSeq_eq hw hp hT z hi)).le.trans
      (norm_weightedScalarPriceTimeJet_trace_le hw hp hT s z _)
  have bochnerNorm (z : X[s]) (i : ℕ) (hi : i ≤ s+1) : ‖weightedScalarPriceTimeJet_bochnerSeq hw hp hT s z i‖ ≤ ‖z‖ :=
    (congrArg norm (bochnerSeq_eq hw hp hT z hi)).le.trans
      (norm_weightedScalarPriceTimeJet_bochner_le hw hp hT s z _)
  have agrees (z : X[s]) (i : ℕ) (hi : i ≤ s) :
      (fun t => weightedScalarPriceTimeJet_traceSeq hw hp hT s z i (clampTimeInterval hT t)) =ᵐ[τ]
        weightedScalarPriceTimeJet_bochnerSeq hw hp hT s z i := by
    rw [traceSeq_eq hw hp hT z hi,bochnerSeq_eq hw hp hT z (hi.trans (Nat.le_succ s))]
    exact weightedScalarPriceTimeJet_trace_bochner_ae hw hp hT s z ⟨i,Nat.lt_succ_iff.mpr hi⟩
  have hau (i : ℕ) (hi : i < s) (t : Θ) : a i t =ᵐ[μ] tu i t := by
    change a i t =ᵐ[μ] weightedScalarPriceTimeJet_traceSeq hw hp hT s u i t
    rw [traceSeq_eq hw hp hT u hi.le]
    exact ha ⟨i,hi⟩ t
  have hbv (i : ℕ) (hi : i < s) (t : Θ) : b i t =ᵐ[μ] tv i t := by
    change b i t =ᵐ[μ] weightedScalarPriceTimeJet_traceSeq hw hp hT s v i t
    rw [traceSeq_eq hw hp hT v hi.le]
    exact hb ⟨i,hi⟩ t
  have h := exists_weightedScalarPriceTimeJet_product hw hp hT hs tu tv U V a b
    ((norm_nonneg u).trans hB) ((norm_nonneg v).trans hC) haB hbB haCont hbCont
    (fun i hi => (traceNorm u i hi).trans hB) (fun i hi => (traceNorm v i hi).trans hC)
    (fun i hi => (bochnerNorm u i hi).trans hB) (fun i hi => (bochnerNorm v i hi).trans hC)
    hau hbv (agrees u) (agrees v) (fun t i hi => traceSeq_weakTest hw hp hT u hi t)
    (fun t i hi => traceSeq_weakTest hw hp hT v hi t) (bochnerSeq_weakTest hw hp hT u) (bochnerSeq_weakTest hw hp hT v)
  refine ⟨h.choose,h.choose_spec.1,fun t => (h.choose_spec.2.1 t 0).trans ?_⟩
  have hu₀ : tu 0 t = (u.val.1 t).val 0 := congrArg (fun p : P => p t) (traceSeq_eq hw hp hT u (Nat.zero_le s))
  have hv₀ : tv 0 t = (v.val.1 t).val 0 := congrArg (fun p : P => p t) (traceSeq_eq hw hp hT v (Nat.zero_le s))
  exact ae_of_all _ fun x => by
    simp only [Fin.val_zero,scalarPriceJetProduct,zero_add,Finset.range_one,Finset.sum_singleton,Nat.choose_zero_right,
      Nat.cast_one,zero_tsub,one_mul,hu₀,hv₀]

end DufetelleMath.Analysis
