/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

/-!
# Growth measured against one positive weight

An arbitrarily small loss in the exponent makes constants and
subpolynomial factors free. Orders add under multiplication, even
when factors are evaluated at different points of a conditional fibre.
-/

variable {α : Type*} {S T : Set α} {W f g : α → ℝ} {a b : ℝ}

def Rate (S : Set α) (W f : α → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ S, |f x| ≤ C * max 1 (W x) ^ (a+ε)

namespace Rate

theorem mono (hf : Rate S W f a) (h : ∀ x ∈ S, |g x| ≤ |f x|) :
    Rate S W g a := by
  intro ε he
  obtain ⟨C,hC,hf⟩ := hf ε he
  exact ⟨C,hC,fun x hx => (h x hx).trans (hf x hx)⟩

theorem restrict (hf : Rate S W f a) (h : T ⊆ S) : Rate T W f a := by
  intro ε he
  obtain ⟨C,hC,hf⟩ := hf ε he
  exact ⟨C,hC,fun x hx => hf x (h hx)⟩

theorem weaken (hf : Rate S W f a) (h : a ≤ b) : Rate S W f b := by
  intro ε he
  obtain ⟨C,hC,hf⟩ := hf ε he
  exact ⟨C,hC,fun x hx => (hf x hx).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (le_max_left _ _) (add_le_add_left h _)) hC.le)⟩

theorem bounded (C : ℝ) (h : ∀ x ∈ S, |f x| ≤ C) : Rate S W f 0 := by
  intro ε he
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx => ?_⟩
  exact (h x hx).trans ((le_max_right 1 _).trans (le_mul_of_one_le_right
    (by positivity) (one_le_rpow (le_max_left _ _) (by linarith))))

theorem const (c : ℝ) : Rate S W (fun _ => c) 0 :=
  bounded |c| (fun _ _ => le_rfl)

theorem add (hf : Rate S W f a) (hg : Rate S W g a) :
    Rate S W (fun x => f x + g x) a := by
  intro ε he
  obtain ⟨C,hC,hf⟩ := hf ε he
  obtain ⟨D,hD,hg⟩ := hg ε he
  refine ⟨C+D,by positivity,fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))

theorem sub (hf : Rate S W f a) (hg : Rate S W g a) :
    Rate S W (fun x => f x - g x) a := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.mono (by intro x _; simp))

theorem abs (hf : Rate S W f a) : Rate S W (fun x => |f x|) a :=
  hf.mono (by intro x _; simp)

theorem mul (hf : Rate S W f a) (hg : Rate S W g b) :
    Rate S W (fun x => f x * g x) (a+b) := by
  intro ε he
  obtain ⟨C,hC,hf⟩ := hf (ε/2) (by positivity)
  obtain ⟨D,hD,hg⟩ := hg (ε/2) (by positivity)
  refine ⟨C*D,by positivity,fun x hx => ?_⟩
  have hw : 0 < max 1 (W x) := by positivity
  rw [abs_mul,show a+b+ε = (a+ε/2)+(b+ε/2) by ring,rpow_add hw,mul_mul_mul_comm]
  exact mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) (by positivity)

theorem left (hf : Rate S W f 0) (hg : Rate S W g b) :
    Rate S W (fun x => f x * g x) b := by simpa only [zero_add] using hf.mul hg

theorem right (hf : Rate S W f a) (hg : Rate S W g 0) :
    Rate S W (fun x => f x * g x) a := by simpa only [add_zero] using hf.mul hg

theorem scale (hf : Rate S W f a) (c : ℝ) : Rate S W (fun x => c * f x) a :=
  (const c).left hf

theorem divConst (hf : Rate S W f a) (c : ℝ) : Rate S W (fun x => f x / c) a := by
  simpa only [div_eq_mul_inv] using hf.right (const c⁻¹)

theorem sq (hf : Rate S W f a) : Rate S W (fun x => f x ^ 2) (a+a) := by
  simpa only [pow_two] using hf.mul hf

theorem sq0 (hf : Rate S W f 0) : Rate S W (fun x => f x ^ 2) 0 := by
  simpa only [zero_add] using hf.sq

theorem power (hf : Rate S W f a) {p : ℝ} (hp : 0 ≤ p) (h : ∀ x ∈ S, 0 ≤ f x) :
    Rate S W (fun x => f x ^ p) (a*p) := by
  rcases hp.eq_or_lt with he|hp
  · subst p
    simpa using (const (S := S) (W := W) 1)
  intro ε he
  obtain ⟨C,hC,hf⟩ := hf (ε/p) (by positivity)
  refine ⟨C^p,by positivity,fun x hx => ?_⟩
  have hw : 0 < max 1 (W x) := by positivity
  have h' := hf x hx
  rw [abs_of_nonneg (h x hx)] at h'
  rw [abs_of_nonneg (Real.rpow_nonneg (h x hx) p),
    show a*p+ε = (a+ε/p)*p by field_simp,rpow_mul hw.le,← mul_rpow hC.le (by positivity)]
  exact rpow_le_rpow (h x hx) h' hp.le

theorem power0 (hf : Rate S W f 0) {p : ℝ} (hp : 0 ≤ p) (h : ∀ x ∈ S, 0 ≤ f x) :
    Rate S W (fun x => f x ^ p) 0 := by simpa only [zero_mul] using hf.power hp h

theorem linear (hf : Rate S W f a) (ha : a < 1) (hw : ∀ x ∈ S, 1 ≤ W x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, f x ≤ C * W x := by
  obtain ⟨C,hC,hh⟩ := hf (1-a) (by linarith)
  refine ⟨C,hC,fun x hx => (le_abs_self _).trans ?_⟩
  simpa only [show a+(1-a) = 1 by ring,rpow_one,max_eq_right (hw x hx)] using hh x hx

theorem pair (hf : Rate S W f a) (hg : Rate T W g b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a+b < 1) (hs : ∀ x ∈ S, 1 ≤ W x) (ht : ∀ x ∈ T, 1 ≤ W x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ y ∈ T, f x * g y ≤ C * (W x + W y) := by
  let ε := (1-a-b)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C,hC,hf⟩ := hf ε he
  obtain ⟨D,hD,hg⟩ := hg ε he
  refine ⟨C*D,by positivity,fun x hx y hy => (le_abs_self _).trans ?_⟩
  have h₁ := hs x hx
  have h₂ := ht y hy
  have hh := hf x hx
  have hk := hg y hy
  rw [max_eq_right h₁] at hh
  rw [max_eq_right h₂] at hk
  have hp : 0 < W x + W y := by linarith
  rw [abs_mul,← Real.rpow_one (W x + W y),
    show (1:ℝ) = (a+ε)+(b+ε) by dsimp [ε]; ring,rpow_add hp,mul_mul_mul_comm]
  exact mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith)
    (by linarith) (by linarith)) hC.le)) (hk.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by linarith) (by linarith) (by linarith)) hD.le))
    (abs_nonneg _) (by positivity)

end Rate
end
end LSV.Interval.Corollaries
