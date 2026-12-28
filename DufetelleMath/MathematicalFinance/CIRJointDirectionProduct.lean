/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointVarianceDirections
import Foundations.Analysis.BinomialPriceProductBudget
import Foundations.Analysis.ObservedBilinear

/-! A bounded product for the full joint price jet of a variance perturbation. -/

open Set
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "E" => cirJointVarianceValue

private theorem jointComponent_eq (p q : D) (h : ∀ t z, E p t z = E q t z)
    (t : Θ) (y : ℝ) (hy : 0 < y) (k : ℕ) (hk : k ≤ s+1) :
    ∀ x, p.val (⟨k,Nat.lt_succ_of_le hk⟩,t,(x,y)) = q.val (⟨k,Nat.lt_succ_of_le hk⟩,t,(x,y)) := by
  induction k with
  | zero => exact fun x => h t (x,y)
  | succ k ih =>
    intro x
    let i : Fin (s+1) := ⟨k,hk⟩
    have e : (fun r => p.val (i.castSucc,t,(r,y))) = fun r => q.val (i.castSucc,t,(r,y)) :=
      funext (ih (Nat.le_of_succ_le hk))
    exact (p.property.2.2.1 i t x y hy).deriv.symm.trans
      ((congrArg (fun f : ℝ → ℝ => deriv f x) e).trans (q.property.2.2.1 i t x y hy).deriv)

/-- The value determines every derivative on positive levels and the extension
vanishes on the complementary half-plane. -/
theorem cirJointVarianceValue_ext (p q : D) (h : ∀ t z, E p t z = E q t z) : p = q := by
  apply Subtype.ext
  apply lp.ext
  funext ⟨i,t,x,y⟩
  rcases lt_or_ge 0 y with hy | hy
  · exact jointComponent_eq p q h t y hy i.val (Nat.le_of_lt_succ i.isLt) x
  · exact (p.property.2.2.2 i t (x,y) hy).trans (q.property.2.2.2 i t (x,y) hy).symm

private theorem jointPriceContDiffAt (p : D) (t : Θ) (x y : ℝ) (hy : 0 < y) (k : ℕ) :
    ContDiffAt ℝ k (fun r => E p t (r,y)) x := by
  have ho : IsOpen Pos := isOpen_lt continuous_const continuous_snd
  have hp := ((cirJointVarianceValue_smooth p t) (x,y) hy).contDiffAt (ho.mem_nhds hy)
  have he : ContDiffAt ℝ ∞ (fun r : ℝ => (r,y)) x := contDiffAt_id.prodMk contDiffAt_const
  exact (hp.comp x he).of_le (by simp : (k : ℕ∞ω) ≤ ∞)

private theorem jointPriceProduct (p q : D) (t : Θ) (x y : ℝ) (hy : 0 < y) (k : ℕ) :
    iteratedDeriv k (fun r => E p t (r,y) * E q t (r,y)) x =
      ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) •
        (iteratedDeriv i (fun r => E p t (r,y)) x * iteratedDeriv (k-i) (fun r => E q t (r,y)) x) := by
  rw [iteratedDeriv_fun_mul (jointPriceContDiffAt p t x y hy k) (jointPriceContDiffAt q t x y hy k)]
  simp only [smul_eq_mul,mul_assoc]

private theorem jointProduct_value (p q : D) :
    ∃ r : D, ‖r‖ ≤ 2^(s+1)*‖p‖*‖q‖ ∧ ∀ t z, E r t z = E p t z * E q t z := by
  let f (t : Θ) (z : State) := E p t z * E q t z
  have hs (t) : ContDiffOn ℝ ∞ (f t) Pos :=
    (cirJointVarianceValue_smooth p t).mul (cirJointVarianceValue_smooth q t)
  have hb (k) (hk : k ≤ s+1) (t : Θ) (x y : ℝ) (hy : 0 < y) :
      ‖iteratedDeriv k (fun r => f t (r,y)) x‖ ≤ 2^(s+1)*‖p‖*‖q‖ := by
    unfold f
    rw [jointPriceProduct p q t x y hy k,mul_assoc ((2 : ℝ)^(s+1))]
    refine (norm_sum_range_binomial_smul_le k _ (B := ‖p‖*‖q‖) ?_).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    intro i hi
    exact (norm_mul _ _).le.trans (mul_le_mul
      (cirJointVarianceValue_price_bound p i (hi.trans hk) t x y hy)
      (cirJointVarianceValue_price_bound q (k-i) ((Nat.sub_le _ _).trans hk) t x y hy)
      (norm_nonneg _) (norm_nonneg _))
  have hc (k) (hk : k ≤ s+1) (x y : ℝ) (hy : 0 < y) :
      Continuous (fun t => iteratedDeriv k (fun r => f t (r,y)) x) := by
    unfold f
    simp_rw [fun t => jointPriceProduct p q t x y hy k]
    apply continuous_finsetSum
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (continuous_const (y := (k.choose i : ℝ))).smul
      ((cirJointVarianceValue_price_continuous p i (hi'.trans hk) x y hy).mul
       (cirJointVarianceValue_price_continuous q (k-i) ((Nat.sub_le _ _).trans hk) x y hy))
  obtain ⟨r,hr,h⟩ := exists_cirJointVarianceDirection s f hs (by positivity) hb hc
  refine ⟨r,hr,fun t z => ?_⟩
  rcases lt_or_ge 0 z.2 with hy | hy
  · exact h t z.1 z.2 hy
  · have hz (a : D) : E a t z = 0 := a.property.2.2.2 0 t z hy
    rw [hz,hz,zero_mul]

private theorem observedScalarProduct {W I J : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : W → I → J → ℝ) (he : ∀ t z, IsLinearMap ℝ (fun p => e p t z))
    (hExt : ∀ p q, (∀ t z, e p t z = e q t z) → p = q)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ p q : W, ∃ r : W, ‖r‖ ≤ K*‖p‖*‖q‖ ∧
      ∀ t z, e r t z = e p t z * e q t z) :
    ∃ F : W →L[ℝ] W →L[ℝ] W, ‖F‖ ≤ K ∧
      ∀ p q t z, e (F p q) t z = e p t z * e q t z := by
  let o (i : I × J) (p : W) := e p i.1 i.2
  have ho (i : I × J) : IsLinearMap ℝ (o i) := he i.1 i.2
  have hs (p q : W) (h : ∀ i, o i p = o i q) : p = q :=
    hExt p q fun t z => h (t,z)
  have hl (i : I × J) (q : W) : IsLinearMap ℝ (fun p => o i p * o i q) := by
    constructor
    · intro p p'
      rw [(ho i).map_add,add_mul]
    · intro c p
      rw [(ho i).map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  have hr (i : I × J) (p : W) : IsLinearMap ℝ (fun q => o i p * o i q) := by
    constructor
    · intro q q'
      rw [(ho i).map_add,mul_add]
    · intro c q
      rw [(ho i).map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have hg (p q : W) : ∃ r : W, ‖r‖ ≤ K*‖p‖*‖q‖ ∧ ∀ i, o i r = o i p * o i q :=
    (h p q).imp fun _ h' => ⟨h'.1,fun i => h'.2 i.1 i.2⟩
  obtain ⟨F,hF,hv⟩ := exists_continuousBilinearMap_of_observations o ho hs
    (fun i p q => o i p * o i q) hl hr hK hg
  exact ⟨F,hF,fun p q t z => hv p q (t,z)⟩

noncomputable local instance cirJointDirectionGroup (T : ℝ) (s : ℕ) :
    NormedAddCommGroup ↥(cirJointVarianceDirections T s) :=
  (cirJointVarianceDirections T s).normedAddCommGroup

noncomputable local instance cirJointDirectionSpace (T : ℝ) (s : ℕ) :
    NormedSpace ℝ ↥(cirJointVarianceDirections T s) :=
  (cirJointVarianceDirections T s).normedSpace

section

variable (T s)

private theorem jointDirectionProduct_exists :
    ∃ F : D →L[ℝ] D →L[ℝ] D, ‖F‖ ≤ 2^(s+1) ∧
      ∀ p q t z, E (F p q) t z = E p t z * E q t z :=
  observedScalarProduct (W := D) (I := Θ) (J := State)
    (cirJointVarianceValue (T := T) (s := s)) (cirJointVarianceValue_linear (T := T) (s := s))
    (cirJointVarianceValue_ext (T := T) (s := s)) (by positivity : 0 ≤ (2 : ℝ)^(s+1))
    (jointProduct_value (T := T) (s := s))

/-- The product retains every price derivative through order s+1. -/
noncomputable def cirJointDirectionProduct : D →L[ℝ] D →L[ℝ] D :=
  (jointDirectionProduct_exists T s).choose

theorem norm_cirJointDirectionProduct_le :
    ‖cirJointDirectionProduct T s‖ ≤ 2^(s+1) :=
  (jointDirectionProduct_exists T s).choose_spec.1

end

theorem cirJointDirectionProduct_value (p q : D) (t : Θ) (z : State) :
    E (cirJointDirectionProduct T s p q) t z = E p t z * E q t z :=
  (jointDirectionProduct_exists T s).choose_spec.2 p q t z

end DufetelleMath.MathematicalFinance
