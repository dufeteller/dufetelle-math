/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointPivotProduct
import DufetelleMath.MathematicalFinance.CIRPivotJetAgreement
import DufetelleMath.MathematicalFinance.CIRJointVarianceJet

/-! Joint multipliers and their first price derivatives on the paired physical pivots. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}
local notation "Coeff" => (Θ → State → ℝ)
local notation "Fields" => (ℕ → Θ → State → ℝ)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 μ[i,w]) 2 τ)
local notation "R[" w "]" => IsCIRJointPivotValue (ν := ν) (rate := rate) hT w
local notation "Z[" u "]" => (fun i : ℤ => (u) i 0)

/-- Realization of a joint multiplier on a pair of finite weak jets. -/
def HasCIRJointPivotProduct (b : Coeff) (u : Y[false]) (v : Y[true]) (n : ℕ) (B₀ B₁ : ℝ) : Prop :=
  ∃ (f : Y[false]) (g : Y[true]), IsCIRTwoWeightPivotJet f g n B₀ B₁ ∧
    R[false] b Z[u] Z[f] ∧ R[true] b Z[v] Z[g]

local notation "J" => HasCIRJointPivotProduct (ν := ν) (rate := rate) hT

include hν hr in
/-- The order-zero value identifies the two physical products across weights.
All higher identities then follow from uniqueness of weak derivatives. -/
theorem hasCIRJointPivotProduct_of_jet {n : ℕ} {u : Y[false]} {v : Y[true]}
    {b : Fields} {C B₀ B₁ : ℝ} (h : IsCIRJointPriceMultiplier (n+1) b C)
    (hu : IsCIRTwoWeightPivotJet u v n B₀ B₁) :
    J (b 0) u v n (2^(n+1)*(C*B₀)) (2^n*(C*B₁)) := by
  have hf := exists_cirJointPivotProduct hν hr hT false (n+1) h hu.light
  have hg := exists_cirJointPivotProduct hν hr hT true n h.truncate hu.heavyJet
  refine ⟨hf.choose,hg.choose,IsCIRTwoWeightPivotJet.of_zero_agreement hν hr
    hf.choose_spec.1 hg.choose_spec.1 ?_,hf.choose_spec.2,hg.choose_spec.2⟩
  intro i
  have ha : μ[i,false] ≪ μ[i,true] := by
    apply Measure.absolutelyContinuous_of_le
    rw [cirLightEnergyMeasure_eq_prod]
    exact cirLightMeasure_le hν hr (i : ℝ) true
  filter_upwards [hf.choose_spec.2 i,hg.choose_spec.2 i,hu.agree i 0 (Nat.zero_le n)]
    with t ht he hd
  refine ht.trans (Filter.EventuallyEq.trans ?_ (ha.ae_eq he).symm)
  exact hd.mono fun z hz => congrArg (b 0 (projIcc 0 T hT t) z * ·) hz

include hν in
private theorem pivotValue_replace (heavy : Bool) {b e : Coeff} {u v : Y[heavy]}
    (h : R[heavy] b Z[u] Z[v]) (he : ∀ t x y, 0 < y → b t (x,y) = e t (x,y)) :
    R[heavy] e Z[u] Z[v] := by
  intro i
  refine (h i).mono fun t ht => ht.trans ?_
  exact (cirEnergyMeasure_ae_factor_pos (rate := rate) hν (i : ℝ) heavy).mono fun z hz =>
    congrArg (· * u i 0 t z) (he _ z.1 z.2 hz)

include hν in
theorem HasCIRJointPivotProduct.congr {n : ℕ} {u : Y[false]} {v : Y[true]} {b e : Coeff}
    {B₀ B₁ : ℝ} (h : J b u v n B₀ B₁) (he : ∀ t x y, 0 < y → b t (x,y) = e t (x,y)) :
    J e u v n B₀ B₁ := by
  obtain ⟨f,g,hfg,hf,hg⟩ := h
  exact ⟨f,g,hfg,pivotValue_replace hν hT false (u := u) (v := f) hf he,
    pivotValue_replace hν hT true (u := v) (v := g) hg he⟩

/-- Derivative of the coefficient at fixed time and factor. -/
noncomputable def cirJointPriceDerivative (e : Coeff) (t : Θ) (z : State) :=
  deriv (fun x => e t (x,z.2)) z.1

include hν hr in
/-- The two multipliers entering a divergence in price. This uses precisely
the extra price derivative of the coefficient for the light top order. -/
theorem hasCIRJointPivotProduct_of_price_bounds {n : ℕ} {u : Y[false]} {v : Y[true]}
    {B₀ B₁ C : ℝ} (hu : IsCIRTwoWeightPivotJet u v n B₀ B₁)
    (e : Coeff) (he : ∀ t, ContDiffOn ℝ ∞ (e t) Pos) (hC : 0 ≤ C)
    (hb : ∀ k ≤ n+2, ∀ t x y, 0 < y → ‖iteratedDeriv k (fun r => e t (r,y)) x‖ ≤ C)
    (hc : ∀ k ≤ n+2, ∀ x y, 0 < y → Continuous (fun t => iteratedDeriv k (fun r => e t (r,y)) x)) :
    J e u v n (2^(n+1)*(C*B₀)) (2^n*(C*B₁)) ∧
    J (cirJointPriceDerivative e) u v n (2^(n+1)*(C*B₀)) (2^n*(C*B₁)) := by
  obtain ⟨b,hm,hw,ht,hs,hd,h₀⟩ := exists_cirJointVarianceJet (n+1) e he hC hb hc
  have h : IsCIRJointPriceMultiplier (n+2) b C :=
    ⟨hC,hm,hw,ht,fun k hk => hs k (Nat.le_of_lt_succ hk),fun k hk => hd k (Nat.le_of_lt_succ hk)⟩
  have h₁ (t : Θ) (x y : ℝ) (hy : 0 < y) : b 1 t (x,y) = cirJointPriceDerivative e t (x,y) := by
    have eq : (fun r => b 0 t (r,y)) = (fun r => e t (r,y)) := funext fun r => h₀ t r y hy
    exact (hd 0 (Nat.zero_le _) t x y hy).deriv.symm.trans (congrArg (fun a => deriv a x) eq)
  exact ⟨HasCIRJointPivotProduct.congr hν hT (hasCIRJointPivotProduct_of_jet hν hr hT h.truncate hu) h₀,
    HasCIRJointPivotProduct.congr hν hT (hasCIRJointPivotProduct_of_jet hν hr hT h.tail hu) h₁⟩

end DufetelleMath.MathematicalFinance
