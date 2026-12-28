/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalJet
import DufetelleMath.MathematicalFinance.CIRPairedFluxAssembly

/-! Reconstruction of the factor current on the paired physical domain. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "H[" i "," w "]" => (Lp ℝ 2 μ[i,w] : Type)
local notation "A[" i "," w "," d "]" => cirClosedEnergyGraph_component ν rate μ[i,w] d
local notation "Field" => (ℝ → ℝ × ℝ → ℝ → ℝ → ℝ)
local notation "Profile" => (Θ → ℝ → ℝ)
local notation "Data[" w "]" => (∀ i : ℤ, ℕ → Lp H[i,w] 2 τ)
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "Y[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "Z[" w "," n "," j "," k "," u "]" => (cirEnergyJetCoord hν hr hT w n k j u).val.2
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "M[" ξ "," e "," b "]" => cirVerticalCurrentValue ν rate hT ξ e b
local notation "R[" w "," n "]" => RealizesCIRFluxPair (T := T) hν hr w n
local notation "J[" w "," n "]" => IsCIRVerticalJet hν hr hT w n

private theorem agree_vertical_current (n : ℕ) (u : X[n]) {f : Data[false]} {g : Data[true]}
    (a : Field) (hf : J[false,n+1] u.val.1 f a) (hg : J[true,n] u.val.2 g a)
    (i : ℤ) (k : Fin (n+1)) :
    ∀ᵐ t ∂τ, f i k.val t =ᵐ[μ[i,false]] g i k.val t := by
  have he := cirTimeEnergy_component_restrictHeavy hν hr hT i _ _
    (cirPairedEnergyJet_restrictHeavy hν hr hT n u i k)
  have hμ : μ[i,false] ≤ (1 : ℝ≥0∞) • μ[i,true] := by
    rw [cirLightEnergyMeasure_eq_prod, one_smul]
    exact cirLightMeasure_le hν hr (i : ℝ) true
  let l := Z[false,n+1,i,k.castSucc,u.val.1]
  let r := Z[true,n,i,k,u.val.2]
  exact cirCurrent_eq_of_observations_time (Measure.absolutelyContinuous_of_le_smul hμ) (σ := τ)
    (u := fun t => A[i,false,0] (l t)) (v := fun t => A[i,false,2] (l t))
    (u' := fun t => A[i,true,0] (r t)) (v' := fun t => A[i,true,2] (r t))
    (f := fun t => f i k.val t) (g := fun t => g i k.val t)
    a (he 0) (he 2) (hf i k.castSucc) (hg i k)

/-- Uniform size of the normalized vertical operator over all orders. -/
noncomputable def cirFactorCurrentBound (ν rate ξ ε : ℝ) : ℝ :=
  cirPerturbedVerticalFluxConstant ν rate * max ε (ξ^2*((2+ε)*ε))

local notation "K[" ξ "," ε "]" => cirFactorCurrentBound ν rate ξ ε

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)] in
include hν hr in
theorem cirFactorCurrentBound_nonneg (ξ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ K[ξ,ε] := by
  unfold cirFactorCurrentBound cirPerturbedVerticalFluxConstant
  have hn := zero_lt_one.trans hν
  positivity

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)] in
private theorem enlargeBudget {w : Bool} {f : Data[w]} {n : ℕ} {B C : ℝ}
    (h : IsCIRPivotJet ν rate w f n B) (hBC : B ≤ C) : IsCIRPivotJet ν rate w f n C :=
  ⟨fun i d hd => (h.bound i d hd).trans hBC,h.centers,h.tests⟩

/-- All vertical current coordinates of the fluctuation in both weights.
The last light derivative does not impose an extra derivative on the heavy state. -/
theorem exists_cirTwoWeightVerticalJet (n : ℕ) (u : X[n]) (ξ : ℝ) {e b : Profile} {ε : ℝ}
    (he : IsCIRFactorCoefficient e ε) (hb : IsCIRFactorCoefficient b ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) :
    let B := K[ξ,ε]*N[n,u]
    ∃ (f : Data[false]) (g : Data[true]), IsCIRTwoWeightPivotJet f g n B B ∧
      J[false,n+1] u.val.1 f M[ξ,e,b] ∧ J[true,n] u.val.2 g M[ξ,e,b] := by
  intro B
  have h₀ := exists_cirVerticalJet hν hr hT false (n+1) u.val.1 ξ he hb hd hc
  have h₁ := exists_cirVerticalJet hν hr hT true n u.val.2 ξ he hb hd hc
  have hk := cirFactorCurrentBound_nonneg hν hr ξ he.nonneg
  have h := agree_vertical_current hν hr hT n u M[ξ,e,b] h₀.choose_spec.2 h₁.choose_spec.2
  exact ⟨h₀.choose,h₁.choose,⟨enlargeBudget h₀.choose_spec.1 (mul_le_mul_of_nonneg_left
    (le_max_left _ _) hk),enlargeBudget h₁.choose_spec.1 (mul_le_mul_of_nonneg_left
    (le_max_right _ _) hk),fun i d hd' => h i ⟨d,Nat.lt_succ_of_le hd'⟩⟩,
    h₀.choose_spec.2,h₁.choose_spec.2⟩

end DufetelleMath.MathematicalFinance
