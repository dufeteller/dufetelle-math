/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointVarianceJet
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Uniform price jets for perturbations depending on the price and the positive factor. -/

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
local notation "Jet[" t "," m "]" =>
  lp (fun _ : Fin (m+2) × Icc (0 : ℝ) t × State => ℝ) ⊤

/-- Bounded horizontal jets, smooth at order zero on the open half-plane.
Only pointwise time continuity is required. The zero extension fixes a unique
representative in the ambient supremum norm. -/
noncomputable def cirJointVarianceDirections (T : ℝ) (s : ℕ) :
    Submodule ℝ (Jet[T,s]) where
  carrier := {b |
    (∀ t, ContDiffOn ℝ ∞ (fun z => b (0,t,z)) {z : State | 0 < z.2}) ∧
    (∀ i z, Continuous fun t => b (i,t,z)) ∧
    (∀ i : Fin (s+1), ∀ t x y, 0 < y →
      HasDerivAt (fun r => b (i.castSucc,t,(r,y))) (b (i.succ,t,(x,y))) x) ∧
    (∀ i t z, z.2 ≤ 0 → b (i,t,z) = 0)}
  zero_mem' := ⟨fun _ => contDiffOn_const, fun _ _ => continuous_const,
    fun _ _ x _ _ => hasDerivAt_const x (0 : ℝ), fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro b c hb hc
    exact ⟨fun t => (hb.1 t).add (hc.1 t), fun i z => (hb.2.1 i z).add (hc.2.1 i z),
      fun i t x y hy => (hb.2.2.1 i t x y hy).add (hc.2.2.1 i t x y hy),
      fun i t z hz => (congrArg₂ (· + ·) (hb.2.2.2 i t z hz) (hc.2.2.2 i t z hz)).trans
        (add_zero _)⟩
  smul_mem' := by
    intro a b hb
    exact ⟨fun t => contDiffOn_const.mul (hb.1 t),
      fun i z => continuous_const.mul (hb.2.1 i z),
      fun i t x y hy => (hb.2.2.1 i t x y hy).const_mul a,
      fun i t z hz => (congrArg (a * ·) (hb.2.2.2 i t z hz)).trans (mul_zero a)⟩

local notation "D" => cirJointVarianceDirections T s

/-- Zeroth component of a perturbation. -/
noncomputable def cirJointVarianceValue (b : D) (t : Θ) (z : State) := b.val (0,t,z)

theorem cirJointVarianceValue_linear (t : Θ) (z : State) :
    IsLinearMap ℝ (fun b : D => cirJointVarianceValue b t z) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem cirJointVarianceValue_smooth (b : D) (t : Θ) :
    ContDiffOn ℝ ∞ (cirJointVarianceValue b t) Pos := b.property.1 t

theorem cirJointVarianceValue_measurable (b : D) (t : Θ) :
    Measurable (cirJointVarianceValue b t) := by
  have ho : IsOpen Pos := isOpen_lt continuous_const continuous_snd
  refine measurable_of_restrict_of_restrict_compl ho.measurableSet
    ((cirJointVarianceValue_smooth b t).continuousOn.domRestrict.measurable) ?_
  have h : (Pos)ᶜ.domRestrict (cirJointVarianceValue b t) = fun _ => 0 :=
    funext fun z => b.property.2.2.2 0 t z.val (le_of_not_gt z.prop)
  rw [h]
  exact measurable_const

theorem cirJointVarianceValue_bound (b : D) (t : Θ) (z : State) :
    ‖cirJointVarianceValue b t z‖ ≤ ‖b‖ :=
  lp.norm_apply_le_norm (by simp) b.val (0,t,z)

private theorem component_eq (b : D) (k : ℕ) (hk : k ≤ s+1)
    (t : Θ) (y : ℝ) (hy : 0 < y) :
    iteratedDeriv k (fun r => cirJointVarianceValue b t (r,y)) =
      fun x => b.val (⟨k,Nat.lt_succ_of_le hk⟩,t,(x,y)) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk)]
    exact funext fun x => (b.property.2.2.1 ⟨k,hk⟩ t x y hy).deriv

theorem cirJointVarianceValue_price_bound (b : D) (k : ℕ) (hk : k ≤ s+1)
    (t : Θ) (x y : ℝ) (hy : 0 < y) :
    ‖iteratedDeriv k (fun r => cirJointVarianceValue b t (r,y)) x‖ ≤ ‖b‖ := by
  rw [component_eq b k hk t y hy]
  exact lp.norm_apply_le_norm (by simp) b.val _

theorem cirJointVarianceValue_price_continuous (b : D) (k : ℕ) (hk : k ≤ s+1)
    (x y : ℝ) (hy : 0 < y) :
    Continuous (fun t => iteratedDeriv k (fun r => cirJointVarianceValue b t (r,y)) x) :=
  (b.property.2.1 ⟨k,Nat.lt_succ_of_le hk⟩ (x,y)).congr fun t =>
    (congrFun (component_eq b k hk t y hy) x).symm

/-- Every admissible perturbation gives a direction of at most the prescribed
norm, agreeing at every point of the physical domain. -/
theorem exists_cirJointVarianceDirection (s : ℕ) (e : Θ → State → ℝ)
    (he : ∀ t, ContDiffOn ℝ ∞ (e t) Pos) (hC : 0 ≤ C)
    (hb : ∀ k ≤ s+1, ∀ t x y, 0 < y → ‖iteratedDeriv k (fun r => e t (r,y)) x‖ ≤ C)
    (hc : ∀ k ≤ s+1, ∀ x y, 0 < y → Continuous (fun t => iteratedDeriv k (fun r => e t (r,y)) x)) :
    ∃ b : cirJointVarianceDirections T s, ‖b‖ ≤ C ∧
      ∀ t x y, 0 < y → cirJointVarianceValue b t (x,y) = e t (x,y) := by
  obtain ⟨b,_,hB,ht,hs,hd,h₀⟩ := exists_cirJointVarianceJet s e he hC hb hc
  let f (i : Fin (s+2) × Θ × State) := (Pos).indicator (b i.1.val i.2.1) i.2.2
  have hf (i) : ‖f i‖ ≤ C := by
    by_cases hz : i.2.2 ∈ Pos
    · exact (congrArg norm (indicator_of_mem hz _)).le.trans (hB _ _ _)
    · simp only [f,indicator_of_notMem hz,norm_zero,hC]
  let a : Jet[T,s] := ⟨f,memℓp_infty ⟨C,by rintro _ ⟨i,rfl⟩; exact hf i⟩⟩
  have ha (i : Fin (s+2)) (t : Θ) (x y : ℝ) (hy : 0 < y) :
      a (i,t,(x,y)) = b i.val t (x,y) :=
    indicator_of_mem (show (x,y) ∈ Pos from hy) _
  have hm : a ∈ cirJointVarianceDirections T s := by
    refine ⟨fun t => (hs 0 (Nat.zero_le _) t).congr (fun z hz => ha 0 t z.1 z.2 hz),?_,?_,?_⟩
    · intro i z
      by_cases hz : z ∈ Pos
      · exact (ht i.val z).congr fun t => (ha i t z.1 z.2 hz).symm
      · exact (continuous_const (y := 0)).congr fun _ => (indicator_of_notMem hz _).symm
    · intro i t x y hy
      rw [ha i.succ t x y hy,funext (fun r => ha i.castSucc t r y hy)]
      exact hd i.val (Nat.le_of_lt_succ i.isLt) t x y hy
    · exact fun _ _ z hz => indicator_of_notMem (show z ∉ Pos from not_lt.mpr hz) _
  exact ⟨⟨a,hm⟩,lp.norm_le_of_forall_le (f := a) hC hf,
    fun t x y hy => (ha 0 t x y hy).trans (h₀ t x y hy)⟩

end DufetelleMath.MathematicalFinance
