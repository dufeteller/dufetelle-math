/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotProduct
import DufetelleMath.MathematicalFinance.CIRFactorMultiplierWeakPrice

/-! Addition and price-independent profiles in the two physical CIR pivots. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) {τ : Measure ℝ}

local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "P[" i "," w "]" => (Lp ℝ 2 μ[i,w] : Type)
local notation "U[" w "]" => (∀ i : ℤ, Lp P[i,w] 2 τ)
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp P[i,w] 2 τ)

include hν hr in
private theorem cirPivotJet_light_ac_heavy (i : ℤ) : μ[i,false] ≪ μ[i,true] := by
  apply Measure.absolutelyContinuous_of_le
  rw [cirLightEnergyMeasure_eq_prod]
  exact cirLightMeasure_le hν hr (i : ℝ) true

private theorem cirPivotJet_add_ae {μ₀ μ₁ : Measure (ℝ × ℝ)} (hac : μ₀ ≪ μ₁)
    {f g : Lp (Lp ℝ 2 μ₀) 2 τ} {f' g' : Lp (Lp ℝ 2 μ₁) 2 τ}
    (hf : ∀ᵐ t ∂τ, f t =ᵐ[μ₀] f' t) (hg : ∀ᵐ t ∂τ, g t =ᵐ[μ₀] g' t) :
    ∀ᵐ t ∂τ, (f + g) t =ᵐ[μ₀] (f' + g') t := by
  filter_upwards [Lp.coeFn_add f g, Lp.coeFn_add f' g', hf, hg] with t he he' h₁ h₂
  rw [he, he', Pi.add_apply, Pi.add_apply]
  exact (Lp.coeFn_add _ _).trans ((h₁.add h₂).trans (hac.ae_eq (Lp.coeFn_add _ _)).symm)

include hν hr in
/-- Addition of weak pivot jets at a fixed weight preserves the common test dates. -/
theorem IsCIRPivotJet.add (heavy : Bool) {n : ℕ} {B C : ℝ} {f g : Y[heavy]}
    (hf : IsCIRPivotJet ν rate heavy f n B) (hg : IsCIRPivotJet ν rate heavy g n C) :
    IsCIRPivotJet ν rate heavy (f + g) n (B + C) := by
  constructor
  · intro i d hd
    exact (norm_add_le (f i d) (g i d)).trans (add_le_add (hf.bound i d hd) (hg.bound i d hd))
  · intro i j d hd
    have hc := cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr (j : ℝ) (i : ℝ) heavy
    exact cirPivotJet_add_ae (Measure.absolutelyContinuous_of_le_smul hc)
      (hf.centers i j d hd) (hg.centers i j d hd)
  · intro i
    have ha (d : ℕ) : ∀ᵐ t ∂τ, (f + g) i d t = f i d t + g i d t :=
      Lp.coeFn_add (f i d) (g i d)
    filter_upwards [hf.tests i, hg.tests i, ae_all_iff.mpr ha] with t ht ht' he
    intro d hd
    rw [he d, he (d+1)]
    exact cirFluxHasWeakPriceDerivative_add hν hr (i : ℝ) heavy (ht d hd) (ht' d hd)

include hν hr in
/-- Addition preserves both weight estimates and agreement through the shared order. -/
theorem IsCIRTwoWeightPivotJet.add {n : ℕ} {B₀ B₁ C₀ C₁ : ℝ}
    {f₀ g₀ : Y[false]} {f₁ g₁ : Y[true]}
    (hf : IsCIRTwoWeightPivotJet f₀ f₁ n B₀ B₁) (hg : IsCIRTwoWeightPivotJet g₀ g₁ n C₀ C₁) :
    IsCIRTwoWeightPivotJet (f₀ + g₀) (f₁ + g₁) n (B₀ + C₀) (B₁ + C₁) :=
  ⟨IsCIRPivotJet.add hν hr false hf.light hg.light,
   IsCIRPivotJet.add hν hr true hf.heavyJet hg.heavyJet,
   fun i d hd => cirPivotJet_add_ae (cirPivotJet_light_ac_heavy hν hr i)
     (hf.agree i d hd) (hg.agree i d hd)⟩

/-- A price-independent profile extended by zero at every positive derivative order. -/
noncomputable def cirConstantPricePivotJet (heavy : Bool) (f : U[heavy]) : Y[heavy] :=
  fun i d => if d = 0 then f i else 0

private theorem cirPivotJet_zero_ae (m : Measure (ℝ × ℝ)) :
    ∀ᵐ t ∂τ, (0 : Lp (Lp ℝ 2 m) 2 τ) t =ᵐ[m] (0 : ℝ × ℝ → ℝ) := by
  filter_upwards [Lp.coeFn_zero (Lp ℝ 2 m) 2 τ] with t ht
  rw [ht, Pi.zero_apply]
  exact Lp.coeFn_zero ℝ 2 m

private theorem cirConstantPricePivotJet_agree {μ₀ μ₁ : Measure (ℝ × ℝ)} (hac : μ₀ ≪ μ₁)
    {f : Lp (Lp ℝ 2 μ₀) 2 τ} {g : Lp (Lp ℝ 2 μ₁) 2 τ} {a : ℝ → ℝ × ℝ → ℝ}
    (hf : ∀ᵐ t ∂τ, f t =ᵐ[μ₀] a t) (hg : ∀ᵐ t ∂τ, g t =ᵐ[μ₁] a t) (d : ℕ) :
    ∀ᵐ t ∂τ, (if d = 0 then f else 0) t =ᵐ[μ₀] (if d = 0 then g else 0) t := by
  by_cases hd : d = 0
  · rw [ite_eq_left hd, ite_eq_left hd]
    filter_upwards [hf, hg] with t ht ht'
    exact ht.trans (hac.ae_eq ht').symm
  · rw [ite_eq_right hd, ite_eq_right hd]
    filter_upwards [cirPivotJet_zero_ae μ₀, cirPivotJet_zero_ae μ₁] with t ht ht'
    exact ht.trans (hac.ae_eq ht').symm

include hν hr in
private theorem cirPivotJet_zero_weak (i : ℤ) (heavy : Bool) :
    cirFluxHasWeakPriceDerivative (ν := ν) (rate := rate) (i : ℝ) heavy 0 0 := by
  let _ : IsFiniteMeasure μ[i,heavy] := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr _ heavy
  intro φ
  rw [← cirFluxWeakTest_apply hν hr (i : ℝ) heavy _ φ,
    ← cirFluxNegativePriceTest_apply hν hr (i : ℝ) heavy _ φ, map_zero, map_zero]

include hν hr in
private theorem isCIRPivotJet_of_constant_price (heavy : Bool) (n : ℕ)
    {B : ℝ} (f : U[heavy]) (a : ℝ → ℝ × ℝ → ℝ)
    (hf : ∀ i : ℤ, ‖f i‖ ≤ B) (ef : ∀ i : ℤ, ∀ᵐ t ∂τ, f i t =ᵐ[μ[i,heavy]] a t)
    (df : ∀ i : ℤ, ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) heavy (f i t) 0) :
    IsCIRPivotJet ν rate heavy (cirConstantPricePivotJet heavy f) n B := by
  constructor
  · intro i d _
    unfold cirConstantPricePivotJet
    split
    · exact hf i
    · exact (norm_zero).trans_le ((norm_nonneg _).trans (hf i))
  · intro i j d _
    have hc := cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr (j : ℝ) (i : ℝ) heavy
    exact cirConstantPricePivotJet_agree (Measure.absolutelyContinuous_of_le_smul hc)
      (ef i) (ef j) d
  · intro i
    filter_upwards [df i, Lp.coeFn_zero P[i,heavy] 2 τ] with t ht he
    have hz : (0 : Lp P[i,heavy] 2 τ) t = 0 := he
    intro d _
    cases d with
    | zero =>
      simpa only [cirConstantPricePivotJet, ite_true, Nat.succ_ne_zero, ite_false, hz] using ht
    | succ d =>
      simpa only [cirConstantPricePivotJet, Nat.succ_ne_zero, ite_false, hz] using
        cirPivotJet_zero_weak hν hr i heavy

include hν hr in
/-- A common physical profile with zero weak price derivative defines a two-weight
jet at every order, with exactly its order-zero budgets. -/
theorem IsCIRTwoWeightPivotJet.of_constant_price (n : ℕ) {B₀ B₁ : ℝ}
    (f : U[false]) (g : U[true]) (a : ℝ → ℝ × ℝ → ℝ)
    (hf : ∀ i : ℤ, ‖f i‖ ≤ B₀) (hg : ∀ i : ℤ, ‖g i‖ ≤ B₁)
    (ef : ∀ i : ℤ, ∀ᵐ t ∂τ, f i t =ᵐ[μ[i,false]] a t)
    (eg : ∀ i : ℤ, ∀ᵐ t ∂τ, g i t =ᵐ[μ[i,true]] a t)
    (df : ∀ i : ℤ, ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) false (f i t) 0)
    (dg : ∀ i : ℤ, ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) true (g i t) 0) :
    IsCIRTwoWeightPivotJet (cirConstantPricePivotJet false f) (cirConstantPricePivotJet true g)
      n B₀ B₁ :=
  ⟨isCIRPivotJet_of_constant_price hν hr false (n+1) f a hf ef df,
   isCIRPivotJet_of_constant_price hν hr true n g a hg eg dg,
   fun i d _ => cirConstantPricePivotJet_agree (cirPivotJet_light_ac_heavy hν hr i)
     (ef i) (eg i) d⟩

include hν hr in
/-- The zero jet at the two weights has both budgets equal to zero. -/
theorem IsCIRTwoWeightPivotJet.zero (n : ℕ) :
    IsCIRTwoWeightPivotJet (0 : Y[false]) (0 : Y[true]) n 0 0 := by
  have hd (heavy : Bool) (i : ℤ) : ∀ᵐ t ∂τ,
      cirFluxHasWeakPriceDerivative (i : ℝ) heavy ((0 : Lp P[i,heavy] 2 τ) t) 0 := by
    filter_upwards [Lp.coeFn_zero P[i,heavy] 2 τ] with t ht
    rw [ht, Pi.zero_apply]
    exact cirPivotJet_zero_weak hν hr i heavy
  have hz (heavy : Bool) : cirConstantPricePivotJet heavy (0 : U[heavy]) = 0 := by
    funext i d
    exact ite_self 0
  have h := IsCIRTwoWeightPivotJet.of_constant_price hν hr n (B₀ := 0) (B₁ := 0)
    (0 : U[false]) (0 : U[true]) 0 (fun _ => (norm_zero).le) (fun _ => (norm_zero).le)
    (fun i => cirPivotJet_zero_ae μ[i,false]) (fun i => cirPivotJet_zero_ae μ[i,true])
    (hd false) (hd true)
  rwa [hz, hz] at h

end DufetelleMath.MathematicalFinance
