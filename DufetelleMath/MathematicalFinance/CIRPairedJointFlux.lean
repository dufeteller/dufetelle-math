/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxProjection
import DufetelleMath.MathematicalFinance.CIRJointFluxValue
import DufetelleMath.MathematicalFinance.CIRPairedFluxAssembly

/-! Two independent joint multipliers on the two-weight physical flux space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "D[" k "]" => (cirJointVarianceDirections T k : Type)
local notation "X[" n "]" => (D[n+1] × D[n+1])
local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n

private theorem componentBudget {D : Type} [NormedAddCommGroup D] (n : ℕ) (x : D × D) {B : ℝ}
    (hB : 0 ≤ B) :
    max (2^(n+1)*(‖x.1‖*B) + 2^(n+1)*(‖x.2‖*B))
      (2^n*(‖x.1‖*B) + 2^n*(‖x.2‖*B)) ≤ 2^(n+2)*‖x‖*B := by
  have ha := mul_le_mul_of_nonneg_right (norm_fst_le x) hB
  have hb := mul_le_mul_of_nonneg_right (norm_snd_le x) hB
  have step (k : ℕ) (hk : k ≤ n+1) :
      2^k*(‖x.1‖*B) + 2^k*(‖x.2‖*B) ≤ 2^(n+2)*‖x‖*B := by
    have hc : (2 : ℝ)^k ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) hk
    refine (add_le_add (mul_le_mul hc ha (by positivity) (by positivity))
      (mul_le_mul hc hb (by positivity) (by positivity))).trans ?_
    rw [pow_succ (2 : ℝ) (n+1)]
    exact le_of_eq (by ring)
  exact max_le (step _ le_rfl) (step _ (Nat.le_succ _))

/-- Multiplication laws at every center, for both weights with distinct
orders and a common physical coefficient pair. -/
def IsCIRPairedJointFlux (n : ℕ) (dx : Bool) (x : X[n]) (U V : Y[n]) : Prop :=
  IsCIRJointFluxValue hν hr hT false (n+1) dx x U.val.1 V.val.1 ∧
  IsCIRJointFluxValue hν hr hT true n dx x U.val.2 V.val.2

/-- Uniform estimate independent of the horizon and the localization center. -/
def HasCIRPairedJointFlux (n : ℕ) (dx : Bool) (x : X[n]) (U : Y[n]) : Prop :=
  ∃ V : Y[n], B[n] V ≤ 2^(n+2)*‖x‖*B[n] U ∧ IsCIRPairedJointFlux hν hr hT n dx x U V

theorem exists_cirPairedJointFlux (n : ℕ) (dx : Bool) (x : X[n]) (U : Y[n]) :
    HasCIRPairedJointFlux hν hr hT n dx x U := by
  have h := exists_cirPairedFluxPivots (T := T) hν hr n U
  have a := h.choose_spec.choose_spec.choose_spec.choose_spec
  have f := cirJointMultiplier_pivots hν hr hT dx x.1 a.1
  have g := cirJointMultiplier_pivots hν hr hT dx x.2 a.2.1
  have hf := f.choose_spec.choose_spec
  have hg := g.choose_spec.choose_spec
  have r := exists_cirPairedFluxJet_of_pivots (T := T) hν hr n hf.1 hg.1
  have b : 0 ≤ B[n] U := (norm_nonneg _).trans (a.1.light.bound 0 0 (Nat.zero_le _))
  have hl := isCIRJointFluxValue_of_pivots hν hr hT false (x := x) (dx := dx)
    a.2.2.1 r.choose_spec.2.1 hf.2.1 hg.2.1
  have hh := isCIRJointFluxValue_of_pivots hν hr hT true (x := x) (dx := dx)
    a.2.2.2 r.choose_spec.2.2 hf.2.2 hg.2.2
  exact ⟨r.choose,r.choose_spec.1.trans (componentBudget n x b),hl,hh⟩

end DufetelleMath.MathematicalFinance
