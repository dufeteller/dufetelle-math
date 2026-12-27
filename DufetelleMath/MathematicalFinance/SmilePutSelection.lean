/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SemiStaticHedge
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Compact smile tests as strips of puts, and rank under row-by-row
selection of quoted strikes. -/

open Set MeasureTheory
open scoped BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A smooth compact spot payoff equals the put strip weighted by
its strike second derivative. -/
theorem compactPayoff_eq_integral_putStrip {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hf'' : Continuous (deriv (deriv f))) (hs : HasCompactSupport f) (s : ℝ) :
    f s = ∫ k, deriv (deriv f) k*putPayoff k s := by
  obtain ⟨a,ha⟩ := hs.bddAbove
  let b := max a s+1
  have hsb : s ≤ b := by
    dsimp only [b]
    linarith only [le_max_right a s]
  have haB : a < b := by
    dsimp only [b]
    linarith only [le_max_left a s]
  have hOut {x : ℝ} (hx : a < x) : x ∉ tsupport f := fun h => (not_lt_of_ge (ha h)) hx
  have hfb : f b = 0 := not_not.mp (fun h => hOut haB (subset_closure h))
  have hdB : deriv f b = 0 := not_not.mp (fun h => hOut haB (support_deriv_subset h))
  let G := fun k : ℝ => (k-s)*deriv f k-f k
  have hDeriv (k : ℝ) : HasDerivAt G ((k-s)*deriv (deriv f) k) k := by
    have h := (((hasDerivAt_id k).sub_const s).mul (hf' k).hasDerivAt).sub (hf k).hasDerivAt
    convert h using 1
    · rfl
    · simp only [id_eq]
      ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ => hDeriv k)
    (((continuous_id.sub continuous_const).mul hf'').intervalIntegrable s b)
  rw [intervalIntegral.integral_of_le hsb] at hI
  calc
    f s = G b-G s := by simp [G,hfb,hdB]
    _ = ∫ k in Ioc s b, (k-s)*deriv (deriv f) k := hI.symm
    _ = ∫ k, deriv (deriv f) k*putPayoff k s := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      apply ae_of_all
      intro k
      by_cases hk : k ∈ Ioc s b
      · rw [indicator_of_mem hk]
        change (k-s)*deriv (deriv f) k = deriv (deriv f) k*putPayoff k s
        rw [putPayoff,max_eq_left (sub_nonneg.mpr hk.1.le),mul_comm]
      · rw [indicator_of_notMem hk]
        by_cases hx : k ≤ s
        · simp [putPayoff,max_eq_right (sub_nonpos.mpr hx)]
        · have hkB : b < k := lt_of_not_ge (fun h => hk ⟨lt_of_not_ge hx,h⟩)
          have he : deriv (deriv f) k = 0 :=
            not_not.mp (fun h => hOut (haB.trans hkB) (tsupport_deriv_subset (support_deriv_subset h)))
          simp [he]

/-- A compact spot test can be replicated using only strikes in its
assigned zone. The second-derivative weight is integrable and has
topological support contained in that zone. -/
theorem compactPayoff_putStrip_in_zone {f : ℝ → ℝ} {K : Set ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hf'' : Continuous (deriv (deriv f))) (hs : HasCompactSupport f)
    (hK : MeasurableSet K) (hz : tsupport f ⊆ K) :
    tsupport (deriv (deriv f)) ⊆ K ∧ Integrable (deriv (deriv f)) volume ∧
      ∀ s, f s = ∫ k in K, deriv (deriv f) k*putPayoff k s := by
  have hs' : tsupport (deriv (deriv f)) ⊆ tsupport f :=
    tsupport_deriv_subset.trans tsupport_deriv_subset
  have hZone := hs'.trans hz
  have hCompact : HasCompactSupport (deriv (deriv f)) := hs.deriv.deriv
  refine ⟨hZone,hf''.integrable_of_hasCompactSupport hCompact,fun s => ?_⟩
  rw [compactPayoff_eq_integral_putStrip hf hf' hf'' hs s,← integral_indicator hK]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  by_cases hk : k ∈ K
  · rw [indicator_of_mem hk]
  · have h0 : deriv (deriv f) k = 0 :=
      not_not.mp (fun h => hk (hZone (subset_closure h)))
    simp [indicator_of_notMem hk,h0]

/-- Multilinearity expands the determinant of a family of weighted
finite strips into determinants of individual strike selections. -/
theorem det_smileQuote_finset_rows {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset κ) (w : ι → κ → ℝ) (u : ι → κ → ι → ℝ) :
    (Matrix.of (fun i j => ∑ k ∈ S i, w i k*u i k j)).det =
      ∑ k ∈ Fintype.piFinset S, (∏ i, w i (k i)) *
        (Matrix.of (fun i j => u i (k i) j)).det := by
  classical
  calc
    _ = (Matrix.of (fun j i => ∑ k ∈ S i, w i k*u i k j)).det := by
      rw [← Matrix.det_transpose]
      rfl
    _ = ∑ k ∈ Fintype.piFinset S, (∏ i, w i (k i)) *
        (Matrix.of (fun j i => u i (k i) j)).det := by
      simp only [Matrix.det_apply',Matrix.of_apply,Finset.prod_univ_sum,Finset.mul_sum,
        Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_congr rfl fun σ _ => by ring
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [← Matrix.det_transpose]; rfl

/-- An invertible finite strip system yields one quoted strike per
zone for which the selected individual sensitivity rows have full
rank. -/
theorem exists_full_rank_puts_on_grid {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset κ) (w : ι → κ → ℝ) (u : ι → κ → ι → ℝ)
    (hRank : (Matrix.of (fun i j => ∑ k ∈ S i, w i k*u i k j)).det ≠ 0) :
    ∃ k : ι → κ, (∀ i, k i ∈ S i) ∧ (Matrix.of (fun i j => u i (k i) j)).det ≠ 0 := by
  classical
  by_contra! h
  apply hRank
  rw [det_smileQuote_finset_rows]
  exact Finset.sum_eq_zero fun k hk => by
    rw [h k (Fintype.mem_piFinset.mp hk),mul_zero]

end DufetelleMath.MathematicalFinance
