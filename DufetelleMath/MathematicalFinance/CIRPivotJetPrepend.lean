/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPivotJetOperations
import DufetelleMath.MathematicalFinance.CIRFactorMultiplierWeakPrice

/-! Order changes for weak price jets in one physical CIR pivot. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} {τ : Measure ℝ}

local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "P[" i "," w "]" => (Lp ℝ 2 μ[i,w] : Type)
local notation "U[" w "]" => (∀ i : ℤ, Lp P[i,w] 2 τ)
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp P[i,w] 2 τ)

/-- Attach a new order-zero profile and shift the remaining coordinates by one. -/
noncomputable def cirPrependPivotJet (heavy : Bool) (g : U[heavy]) (u : Y[heavy]) : Y[heavy] :=
  fun i d => match d with
  | 0 => g i
  | k + 1 => u i k

variable {heavy : Bool} {n : ℕ} {B : ℝ}

/-- The weak price derivative inherits the same bound on the shorter jet. -/
theorem IsCIRPivotJet.tail {u : Y[heavy]} (h : IsCIRPivotJet (τ := τ) ν rate heavy u (n+1) B) :
    IsCIRPivotJet (τ := τ) ν rate heavy (fun i k => u i (k+1)) n B :=
  ⟨fun i d hd => h.bound i (d+1) (Nat.succ_le_succ hd),
    fun i j d hd => h.centers i j (d+1) (Nat.succ_le_succ hd),
    fun i => (h.tests i).mono fun _ ht d hd => ht (d+1) (Nat.succ_lt_succ hd)⟩

/-- Drop the highest order without changing any of the retained coordinates. -/
theorem IsCIRPivotJet.truncate {u : Y[heavy]} (h : IsCIRPivotJet (τ := τ) ν rate heavy u (n+1) B) :
    IsCIRPivotJet (τ := τ) ν rate heavy u n B :=
  ⟨fun i d hd => h.bound i d (Nat.le_succ_of_le hd),
    fun i j d hd => h.centers i j d (Nat.le_succ_of_le hd),
    fun i => (h.tests i).mono fun _ ht d hd => ht d (Nat.lt_succ_of_lt hd)⟩

/-- At order zero only the norm and the compatibility of the centers are required. -/
theorem IsCIRPivotJet.of_zero_order (g : U[heavy]) (B : ℝ)
    (hg : ∀ i : ℤ, ‖g i‖ ≤ B)
    (hc : ∀ i j : ℤ, ∀ᵐ t ∂τ, g i t =ᵐ[μ[i,heavy]] g j t) :
    IsCIRPivotJet (τ := τ) ν rate heavy (fun i _ => g i) 0 B :=
  ⟨fun i _ _ => hg i, fun i j _ _ => hc i j,
    fun _ => ae_of_all _ fun _ d hd => (Nat.not_lt_zero d hd).elim⟩

/-- A compatible primitive with the same bound raises the jet order by one. -/
theorem IsCIRPivotJet.prepend {u : Y[heavy]} (h : IsCIRPivotJet (τ := τ) ν rate heavy u n B) (g : U[heavy])
    (hg : ∀ i : ℤ, ‖g i‖ ≤ B)
    (hc : ∀ i j : ℤ, ∀ᵐ t ∂τ, g i t =ᵐ[μ[i,heavy]] g j t)
    (hd : ∀ i : ℤ, ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) heavy (g i t) (u i 0 t)) :
    IsCIRPivotJet (τ := τ) ν rate heavy (cirPrependPivotJet heavy g u) (n+1) B := by
  constructor
  · intro i d he
    cases d with
    | zero => exact hg i
    | succ k => exact h.bound i k (Nat.le_of_succ_le_succ he)
  · intro i j d he
    cases d with
    | zero => exact hc i j
    | succ k => exact h.centers i j k (Nat.le_of_succ_le_succ he)
  · intro i
    filter_upwards [hd i, h.tests i] with t ht ht'
    intro d he
    cases d with
    | zero => exact ht
    | succ k => exact ht' k (Nat.lt_of_succ_lt_succ he)

end DufetelleMath.MathematicalFinance
