/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CalibratedTreeLikelihood
import Mathlib.Data.Rat.Cast.Order

/-! Exact rational verification of the tangent-price regime in Proposition 20.1. -/

open Finset Filter
open scoped BigOperators Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private def checkedCalibratedTreeBoundsFrom
    (d : ℚ) (K : ℕ → ℚ) (n : ℕ) (initial : ℚ × ℚ) : ℕ → Option (ℚ × ℚ)
  | 0 => some initial
  | fuel+1 =>
    if 0 ≤ K n ∧ initial.1 < 1 then
      checkedCalibratedTreeBoundsFrom d K (n+1) (calibratedTreeBoundsStep d (K n) initial) fuel
    else
      none

/-- Evaluate the exact rational budgets of Proposition 20.1. A negative
budget or a failed strict likelihood denominator test requests recalibration. -/
def checkedCalibratedTreeBounds (d : ℚ) (K : List ℚ) : Option (ℚ × ℚ) :=
  if 0 ≤ d then
    checkedCalibratedTreeBoundsFrom d (fun n => K[n]?.getD 0) 0 (0,0) K.length
  else
    none

private theorem checkedCalibratedTreeBoundsFrom_sound
    (d : ℚ) (K : ℕ → ℚ) (n fuel : ℕ) (bounds : ℚ × ℚ)
    (h : checkedCalibratedTreeBoundsFrom d K n (calibratedTreeBounds d K n) fuel = some bounds) :
    bounds = calibratedTreeBounds d K (n+fuel) ∧
      ∀ i, n ≤ i → i < n+fuel → 0 ≤ K i ∧ (calibratedTreeBounds d K i).1 < 1 := by
  induction fuel generalizing n with
  | zero =>
    refine ⟨(Option.some.inj h).symm,?_⟩
    intro i hi hi'
    omega
  | succ fuel ih =>
    rw [checkedCalibratedTreeBoundsFrom] at h
    split at h
    · rename_i hStep
      have h' := ih (n+1) h
      rw [show n+(fuel+1) = (n+1)+fuel by omega]
      refine ⟨h'.1,fun i hi hi' => ?_⟩
      by_cases he : i = n
      · simpa only [he] using hStep
      · exact h'.2 i (by omega) hi'
    · contradiction

/-- A successful exact rational check certifies every denominator and
returns the terminal value of the mathematical recurrence. -/
theorem checkedCalibratedTreeBounds_sound (d : ℚ) (K : List ℚ) (bounds : ℚ × ℚ)
    (h : checkedCalibratedTreeBounds d K = some bounds) :
    let k := fun i => K[i]?.getD 0
    0 ≤ d ∧ bounds = calibratedTreeBounds d k K.length ∧
      ∀ i < K.length, 0 ≤ k i ∧ (calibratedTreeBounds d k i).1 < 1 := by
  intro k
  unfold checkedCalibratedTreeBounds at h
  split at h
  · rename_i hd
    obtain ⟨hB,hPos⟩ := checkedCalibratedTreeBoundsFrom_sound d k 0 K.length bounds h
    exact ⟨hd,by simpa only [zero_add] using hB,fun i hi => hPos i (Nat.zero_le _) (by simpa using hi)⟩
  · contradiction

/-- The exact rational recurrence agrees with the real bounds in the
likelihood theorem after casting its inputs. -/
theorem calibratedTreeBounds_ratCast (d : ℚ) (K : ℕ → ℚ) (n : ℕ) :
    ((calibratedTreeBounds d K n).1 : ℝ) = (calibratedTreeBounds (d : ℝ) (fun i => (K i : ℝ)) n).1 ∧
    ((calibratedTreeBounds d K n).2 : ℝ) = (calibratedTreeBounds (d : ℝ) (fun i => (K i : ℝ)) n).2 := by
  induction n with
  | zero => simp [calibratedTreeBounds]
  | succ n ih =>
    simp only [calibratedTreeBounds,calibratedTreeBoundsStep,calibratedTreeStepBudget]
    push_cast
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

/-- The relative path likelihood propagated with the exact fibre
movement correction for a shock of amplitude `s`. -/
noncomputable def calibratedTreeLikelihood {Ω : Type*} [Fintype Ω]
    (w : ℕ → Ω → Ω → ℝ) (m k g : ℕ → Ω → ℝ) (s : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x =>
    let prev := calibratedTreeLikelihood w m k g s n
    let T := ∑ y,w n x y*prev y
    let S := ∑ y,w n x y*m n y*prev y
    prev x*(1+g n x*calibratedTreeRelativeMove (s*k n x) T S)

/-- A successful rational check gives the tangent-price certificate for
the exact finite likelihood recursion. The first term is its actual
derivative at the reference. -/
theorem checked_calibratedTree_tangent_price
    {Ω : Type*} [Fintype Ω]
    (d : ℚ) (K : List ℚ) (bounds : ℚ × ℚ)
    (checked : checkedCalibratedTreeBounds d K = some bounds)
    (w : ℕ → Ω → Ω → ℝ) (m k g : ℕ → Ω → ℝ)
    (hw : ∀ n x y, 0 ≤ w n x y) (hm : ∀ n x, 0 ≤ m n x)
    (hOne : ∀ n x, ∑ y,w n x y = 1) (hMean : ∀ n x, ∑ y,w n x y*m n y = 1)
    (hmB : ∀ n x, |1-m n x| ≤ (d : ℝ))
    (hk : ∀ n < K.length, ∀ x, |k n x| ≤ ((K[n]?.getD 0 : ℚ) : ℝ))
    (hg : ∀ n x, |g n x| ≤ 1)
    (referenceMass payoff : Ω → ℝ) (hMass : ∀ x, 0 ≤ referenceMass x) :
    let price := fun s => ∑ x,referenceMass x*payoff x*calibratedTreeLikelihood w m k g s K.length x
    let tangent := ∑ x,referenceMass x*payoff x*calibratedTreeTangent w m k g K.length x
    HasDerivAt price tangent 0 ∧
      |price 1-price 0-tangent| ≤ (bounds.2 : ℝ)*(∑ x,referenceMass x*|payoff x|) := by
  intro price tangent
  let N := K.length
  let L := fun n s x => calibratedTreeLikelihood w m k g s n x
  let kBound := fun n : ℕ => K[n]?.getD 0
  let kR (n : ℕ) : ℝ := if n < N then (kBound n : ℝ) else 0
  have hAgree (n : ℕ) (hn : n ≤ N) :
      calibratedTreeBounds (d : ℝ) kR n = calibratedTreeBounds (d : ℝ) (fun i => (kBound i : ℝ)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [calibratedTreeBounds,calibratedTreeBounds,ih (Nat.le_of_succ_le hn)]
      simp [kR,show n < N from hn]
  obtain ⟨hd,hFinal,hValid⟩ := checkedCalibratedTreeBounds_sound d K bounds checked
  have hD (n : ℕ) (hn : n < N) : (calibratedTreeBounds (d : ℝ) kR n).1 < 1 := by
    rw [hAgree n hn.le,← (calibratedTreeBounds_ratCast d kBound n).1]
    exact_mod_cast (hValid n hn).2
  have hK₀ (n : ℕ) : 0 ≤ kR n := by
    dsimp only [kR]
    split
    · rename_i hn
      exact_mod_cast (hValid n hn).1
    · exact le_rfl
  have hL := hasDerivAt_calibratedTree_likelihood N w m k g L hOne hMean
    (fun _ => Eventually.of_forall (fun _ => rfl)) (fun n _ x => Eventually.of_forall (fun s => by
      change L (n+1) s x = _
      rfl))
  refine ⟨HasDerivAt.fun_sum (fun x _ => ((hL N le_rfl x).2.const_mul (referenceMass x*payoff x))),?_⟩
  let t := calibratedTreeTangent w m k g
  let L₁ := fun n => L n 1
  have hBounds := calibratedTree_likelihood_bounds N (d : ℝ) kR (by exact_mod_cast hd) hK₀ w m L₁ t k g
    hw hm hOne hMean hmB (fun n hn x => by simpa [kR,hn] using hk n hn x) hg (fun _ => rfl) (fun _ => rfl)
    (fun n _ x => by simp only [L₁,L,calibratedTreeLikelihood,one_mul])
    (fun _ _ _ => rfl) hD
  have hR (x : Ω) : |L₁ N x-1-t N x| ≤ (bounds.2 : ℝ) := by
    have hb := (hBounds N le_rfl x).2
    rw [hAgree N le_rfl,← (calibratedTreeBounds_ratCast d kBound N).2,← hFinal] at hb
    exact hb
  have hP₀ : price 0 = ∑ x,referenceMass x*payoff x :=
    Finset.sum_congr rfl (fun x _ => by
      change referenceMass x*payoff x*L N 0 x = _
      rw [(hL N le_rfl x).1,mul_one])
  rw [hP₀]
  exact abs_calibratedTree_tangent_price_error_le referenceMass payoff (L₁ N) (t N) hMass hR

end DufetelleMath.MathematicalFinance
