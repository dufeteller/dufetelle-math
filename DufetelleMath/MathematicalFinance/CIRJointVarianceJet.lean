/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Classical price derivatives of a joint perturbation on the positive factor domain. -/

open Set
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {s : ℕ} {C : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}

private theorem smooth_price_slices {e : State → ℝ} (h : ContDiffOn ℝ ∞ e Pos) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z : State => iteratedDeriv k (fun x => e (x,z.2)) z.1) Pos := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero,Prod.mk.eta] using h
  | succ k ih =>
    let f := fun z : State => iteratedDeriv k (fun x => e (x,z.2)) z.1
    have ho : IsOpen Pos := isOpen_lt continuous_const continuous_snd
    have hf : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (1,0)) Pos :=
      (ih.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
    refine hf.congr fun z hz => ?_
    have hp : HasDerivAt (fun x : ℝ => (x,z.2)) (1,0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have hfd : DifferentiableAt ℝ f ((fun x : ℝ => (x,z.2)) z.1) :=
      ((ih z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have hd : HasDerivAt (fun x => f (x,z.2)) (fderiv ℝ f z (1,0)) z.1 :=
      HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f z) (f := fun x => (x,z.2))
        z.1 hfd.hasFDerivAt hp
    rw [iteratedDeriv_succ]
    exact hd.deriv

/-- Only the first s+1 price derivatives are bounded. The extension to
nonpositive factors is zero and imposes no smoothness across the boundary. -/
theorem exists_cirJointVarianceJet (s : ℕ) (e : Θ → State → ℝ)
    (he : ∀ t, ContDiffOn ℝ ∞ (e t) Pos) (hC : 0 ≤ C)
    (hb : ∀ k ≤ s+1, ∀ t x y, 0 < y → ‖iteratedDeriv k (fun r => e t (r,y)) x‖ ≤ C)
    (hc : ∀ k ≤ s+1, ∀ x y, 0 < y → Continuous (fun t => iteratedDeriv k (fun r => e t (r,y)) x)) :
    ∃ b : ℕ → Θ → State → ℝ, (∀ k t, Measurable (b k t)) ∧ (∀ k t z, ‖b k t z‖ ≤ C) ∧
      (∀ k z, Continuous (fun t => b k t z)) ∧
      (∀ k ≤ s, ∀ t, ContDiffOn ℝ ∞ (b k t) Pos) ∧
      (∀ k ≤ s, ∀ t x y, 0 < y → HasDerivAt (fun r => b k t (r,y)) (b (k+1) t (x,y)) x) ∧
      (∀ t x y, 0 < y → b 0 t (x,y) = e t (x,y)) := by
  let d (k : ℕ) (t : Θ) (z : State) := iteratedDeriv k (fun r => e t (r,z.2)) z.1
  let b := fun k t => (Pos).indicator (d (min k (s+1)) t)
  have ho : IsOpen Pos := isOpen_lt continuous_const continuous_snd
  have hs (k : ℕ) (t : Θ) : ContDiffOn ℝ ∞ (b k t) Pos :=
    (smooth_price_slices (he t) _).congr fun z hz => indicator_of_mem hz _
  refine ⟨b,?_,?_,?_,fun k _ t => hs k t,?_,?_⟩
  · intro k t
    refine measurable_of_restrict_of_restrict_compl ho.measurableSet
      ((hs k t).continuousOn.domRestrict.measurable) ?_
    have h : (Pos)ᶜ.domRestrict (b k t) = fun _ => 0 :=
      funext fun z => indicator_of_notMem z.prop _
    rw [h]
    exact measurable_const
  · intro k t z
    by_cases hz : z ∈ Pos
    · exact (congrArg norm (indicator_of_mem hz _)).le.trans
        (hb _ (min_le_right k _) t z.1 z.2 hz)
    · simp only [b,indicator_of_notMem hz,norm_zero,hC]
  · intro k z
    by_cases hz : z ∈ Pos
    · exact (hc _ (min_le_right k _) z.1 z.2 hz).congr fun t =>
        (indicator_of_mem hz (d (min k (s+1)) t)).symm
    · exact (continuous_const (y := 0)).congr fun _ => (indicator_of_notMem hz _).symm
  · intro k hk t x y hy
    have h₀ : (fun r => b k t (r,y)) = iteratedDeriv k (fun r => e t (r,y)) := by
      funext r
      exact (indicator_of_mem (show (r,y) ∈ Pos from hy) _).trans
        (congrArg (fun i => d i t (r,y)) (min_eq_left (Nat.le_succ_of_le hk)))
    have h₁ : b (k+1) t (x,y) = iteratedDeriv (k+1) (fun r => e t (r,y)) x :=
      (indicator_of_mem (show (x,y) ∈ Pos from hy) _).trans
        (congrArg (fun i => d i t (x,y)) (min_eq_left (Nat.succ_le_succ hk)))
    have hpair : DifferentiableAt ℝ (fun r : ℝ => (r,y)) x :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const y)
    have hdd : DifferentiableAt ℝ (b k t) ((fun r : ℝ => (r,y)) x) :=
      ((hs k t (x,y) hy).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    have hdiff : DifferentiableAt ℝ (fun r => b k t (r,y)) x :=
      DifferentiableAt.comp (g := b k t) (f := fun r => (r,y)) x hdd hpair
    rw [h₁,iteratedDeriv_succ,← h₀]
    exact hdiff.hasDerivAt
  · intro t x y hy
    change (Pos).indicator (d (min 0 (s+1)) t) (x,y) = _
    rw [indicator_of_mem (show (x,y) ∈ Pos from hy),min_eq_left (Nat.zero_le _)]
    simp only [d,iteratedDeriv_zero]

end DufetelleMath.MathematicalFinance
