/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPivotJetPrepend
import DufetelleMath.MathematicalFinance.CIRMarkedFactorLeibniz
import Foundations.MeasureTheory.JointPivotMultiplierTime

/-! Joint price-factor multipliers of finite physical price jets. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "Coeff" => (Θ → State → ℝ)
local notation "Fields" => (ℕ → Θ → State → ℝ)

/-- The price derivatives are bounded and continuous in time at fixed spatial
points. Smoothness is needed only on the open half-plane below the last order. -/
structure IsCIRJointPriceMultiplier (n : ℕ) (b : Fields) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  measurable : ∀ k t, Measurable (b k t)
  bound : ∀ k t z, ‖b k t z‖ ≤ C
  time : ∀ k z, Continuous (fun t => b k t z)
  smooth : ∀ k < n, ∀ t, ContDiffOn ℝ ∞ (b k t) Pos
  price : ∀ k < n, ∀ t x y, 0 < y →
    HasDerivAt (fun r => b k t (r,y)) (b (k+1) t (x,y)) x

theorem IsCIRJointPriceMultiplier.tail {n : ℕ} {b : Fields} {C : ℝ}
    (h : IsCIRJointPriceMultiplier (n+1) b C) :
    IsCIRJointPriceMultiplier n (fun k => b (k+1)) C :=
  ⟨h.nonneg,fun k => h.measurable (k+1),fun k => h.bound (k+1),fun k => h.time (k+1),
    fun k hk => h.smooth (k+1) (Nat.succ_lt_succ hk),fun k hk =>
      h.price (k+1) (Nat.succ_lt_succ hk)⟩

theorem IsCIRJointPriceMultiplier.truncate {n : ℕ} {b : Fields} {C : ℝ}
    (h : IsCIRJointPriceMultiplier (n+1) b C) : IsCIRJointPriceMultiplier n b C :=
  ⟨h.nonneg,h.measurable,h.bound,h.time,fun k hk => h.smooth k (Nat.lt_succ_of_lt hk),
    fun k hk => h.price k (Nat.lt_succ_of_lt hk)⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) heavy
local notation "P[" i "]" => (Lp (Lp ℝ 2 μ[i]) 2 τ : Type)
local notation "U" => (∀ i : ℤ, P[i])
local notation "Y" => (∀ i : ℤ, ℕ → P[i])
local notation "r[" t "]" => projIcc 0 T hT t

/-- Order-zero product read on the physical pivot, with equality at almost
every date and spatial point on every band. -/
def IsCIRJointPivotValue (b : Coeff) (u v : U) : Prop :=
  ∀ i : ℤ, ∀ᵐ t ∂τ, v i t =ᵐ[μ[i]] fun z => b r[t] z * u i t z

local notation "R" => IsCIRJointPivotValue (ν := ν) (rate := rate) hT heavy
local notation "J" => IsCIRPivotJet ν rate heavy
local notation "Z[" u "]" => (fun i : ℤ => (u) i 0)

include hν hr in
private theorem pivotValue_centers {b : Coeff} {u v : U} (hv : R b u v)
    (i j : ℤ) (hu : ∀ᵐ t ∂τ, u i t =ᵐ[μ[i]] u j t) :
    ∀ᵐ t ∂τ, v i t =ᵐ[μ[i]] v j t := by
  have ha := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr (j : ℝ) (i : ℝ) heavy)
  filter_upwards [hv i,hv j,hu] with t hi hj ht
  refine hi.trans (Filter.EventuallyEq.trans ?_ (ha.ae_eq hj).symm)
  exact ht.mono fun z hz => congrArg (b r[t] z * ·) hz

include hν hr in
private theorem pivotValue_zero {n : ℕ} {b : Fields} {B C : ℝ} {u : Y}
    (h : IsCIRJointPriceMultiplier n b C) (hu : J u n B) :
    ∃ v : U, (∀ i, ‖v i‖ ≤ 2^n * (C*B)) ∧
      (∀ i j : ℤ, ∀ᵐ t ∂τ, v i t =ᵐ[μ[i]] v j t) ∧ R (b 0) Z[u] v := by
  have op (i : ℤ) := exists_bochnerJointMultiplier μ[i] hT (b 0) (h.measurable 0)
    h.nonneg (h.bound 0) (h.time 0)
  let v (i : ℤ) := (op i).choose (u i 0)
  have he : R (b 0) Z[u] v := fun i => (op i).choose_spec.2 _
  refine ⟨v,fun i => ?_,fun i j => pivotValue_centers hν hr hT heavy he i j
    (hu.centers i j 0 (Nat.zero_le _)),he⟩
  have hi := hu.bound i 0 (Nat.zero_le _)
  have hB := (norm_nonneg _).trans hi
  exact ((op i).choose.le_of_opNorm_le (op i).choose_spec.1 _).trans
    ((mul_le_mul_of_nonneg_left hi h.nonneg).trans
      (le_mul_of_one_le_left (mul_nonneg h.nonneg hB) (one_le_pow₀ (by norm_num))))

include hν hr in
private theorem pivotValue_step {n : ℕ} {b : Fields} {C B : ℝ} {u : Y} {f g v : U}
    (h : IsCIRJointPriceMultiplier (n+1) b C) (hu : J u (n+1) B)
    (hv : R (b 0) Z[u] v) (hf : R (b 1) Z[u] f) (hg : R (b 0) (fun i => u i 1) g) (i : ℤ) :
    ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) heavy (v i t) ((f i + g i) t) := by
  filter_upwards [hu.tests i,hv i,hf i,hg i,Lp.coeFn_add (f i) (g i)] with t ht he hd he' hadd
  refine cirFluxHasWeakPriceDerivative_jointMul hν hr (i : ℝ) heavy
    (b 0 r[t]) (b 1 r[t]) (h.smooth 0 (Nat.zero_lt_succ n) r[t])
    (h.price 0 (Nat.zero_lt_succ n) r[t]) (ht 0 (Nat.zero_lt_succ n)) he ?_
  rw [hadd,Pi.add_apply]
  exact (Lp.coeFn_add _ _).trans (hd.add he')

include hν hr in
/-- Each weak price differentiation can hit the joint multiplier or the
physical field. Both branches keep the same centers, giving a factor two
per differentiation in the uniform estimate. -/
theorem exists_cirJointPivotProduct (n : ℕ) {b : Fields} {C B : ℝ} {u : Y}
    (h : IsCIRJointPriceMultiplier n b C) (hu : J u n B) :
    ∃ v : Y, J v n (2^n * (C*B)) ∧ R (b 0) Z[u] Z[v] := by
  induction n generalizing u b with
  | zero =>
    have hv := pivotValue_zero hν hr hT heavy h hu
    exact ⟨fun i _ => hv.choose i,
      IsCIRPivotJet.of_zero_order hv.choose _ hv.choose_spec.1 hv.choose_spec.2.1,hv.choose_spec.2.2⟩
  | succ n ih =>
    have hv := pivotValue_zero hν hr hT heavy h hu
    have hf := ih h.tail hu.truncate
    have hg := ih h.truncate hu.tail
    have hsum : J (hf.choose+hg.choose) n (2^(n+1)*(C*B)) := by
      rw [pow_succ',mul_assoc,two_mul]
      exact IsCIRPivotJet.add hν hr heavy hf.choose_spec.1 hg.choose_spec.1
    have hd := pivotValue_step hν hr hT heavy h hu hv.choose_spec.2.2
      hf.choose_spec.2 hg.choose_spec.2
    exact ⟨cirPrependPivotJet heavy hv.choose (hf.choose+hg.choose),
      hsum.prepend hv.choose hv.choose_spec.1 hv.choose_spec.2.1 hd,hv.choose_spec.2.2⟩

end DufetelleMath.MathematicalFinance
