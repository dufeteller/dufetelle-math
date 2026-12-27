/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxJetProjection
import DufetelleMath.MathematicalFinance.CIRPairedFluxJetSources
import DufetelleMath.MathematicalFinance.CIRPivotJetAgreement

/-! Recovering the two scalar pivot jets of a paired physical source. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem restrictComponents {α : Type} [MeasurableSpace α] {μ σ : Measure α}
    {τ : Measure ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : σ ≤ C • μ)
    (u v : Lp (Lp ℝ 2 μ) 2 τ) (u' v' : Lp (Lp ℝ 2 σ) 2 τ)
    (h : let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hC hμ
         (R.prodMap R).compLpL 2 τ (bochnerPair u v) = bochnerPair u' v') :
    ∀ᵐ t ∂τ, (u' t =ᵐ[σ] u t) ∧ (v' t =ᵐ[σ] v t) := by
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hC hμ
  filter_upwards [(R.prodMap R).coeFn_compLpL (bochnerPair u v),
    bochnerPair_ae u v,bochnerPair_ae u' v'] with t ht ht₁ ht₂
  have he : (u' t,v' t) = (R (u t), R (v t)) := ht₂.symm.trans
    ((congrArg (fun w : Lp (Lp ℝ 2 σ × Lp ℝ 2 σ) 2 τ => w t) h.symm).trans
      (ht.trans (congrArg (R.prodMap R) ht₁)))
  rw [Prod.mk.injEq] at he
  rw [he.1,he.2]
  exact ⟨Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ (u t),
    Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ (v t)⟩

theorem IsCIRPivotJet.enlarge {ν rate B C : ℝ} {τ : Measure ℝ} {n : ℕ} {w : Bool}
    {f : ∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (cirEnergyMeasure ν rate (i : ℝ) w)) 2 τ}
    (h : IsCIRPivotJet ν rate w f n B) (hBC : B ≤ C) : IsCIRPivotJet ν rate w f n C :=
  ⟨fun i d hd => (h.bound i d hd).trans hBC,h.centers,h.tests⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i : ℝ) b
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (μ[i,b])) 2 τ)
local notation "X[" b "," n "]" => cirWeakFluxJet (T := T) hν hr b n
local notation "P[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "A[" b "," n "]" => cirFluxJetCoord (T := T) hν hr b n

local notation "N[" b "," n "]" => cirOneWeightFluxJetNorm (T := T) hν hr b n
local notation "R[" b "," n "]" => RealizesCIRFluxPair (T := T) hν hr b n

local notation "B[" n "]" => cirPairedFluxJetNorm (T := T) hν hr n

private theorem pivotAgreement {n : ℕ} {U : P[n]} {f₀ g₀ : Y[false]} {f₁ g₁ : Y[true]}
    (e : R[false,n+1] U.val.1 f₀ g₀) (e' : R[true,n] U.val.2 f₁ g₁) (i : ℤ) :
    ∀ᵐ t ∂τ, (f₀ i 0 t =ᵐ[μ[i,false]] f₁ i 0 t) ∧ (g₀ i 0 t =ᵐ[μ[i,false]] g₁ i 0 t) := by
  have h : μ[i,false] ≤ (1 : ℝ≥0∞) • μ[i,true] := by
    rw [cirLightEnergyMeasure_eq_prod,one_smul]
    exact cirLightMeasure_le hν hr (i : ℝ) true
  apply restrictComponents ENNReal.one_ne_top h (f₁ i 0) (g₁ i 0) (f₀ i 0) (g₀ i 0)
  have he := cirTwoWeightFluxPriceSpace_restrict_apply (T := T) hν hr n U 0 i
  exact (congrArg (cirBochnerFluxData_restrictHeavy hν hr (i : ℝ)) (e' i 0).symm).trans
    (he.trans (e i (0 : Fin (n+1)).castSucc))

/-- Decomposition of both components over the same pair of weights. -/
def HasCIRPairedFluxPivots (n : ℕ) (U : P[n]) : Prop :=
    ∃ (f₀ g₀ : Y[false]) (f₁ g₁ : Y[true]),
      IsCIRTwoWeightPivotJet f₀ f₁ n (B[n] U) (B[n] U) ∧
      IsCIRTwoWeightPivotJet g₀ g₁ n (B[n] U) (B[n] U) ∧
      R[false,n+1] U.val.1 f₀ g₀ ∧ R[true,n] U.val.2 f₁ g₁

/-- The projections of a physical source preserve every center and common
order, with both components bounded by the native paired norm. -/
theorem exists_cirPairedFluxPivots (n : ℕ) (U : P[n]) :
    HasCIRPairedFluxPivots (T := T) hν hr n U := by
  have hl := exists_cirFluxJetPivots (T := T) hν hr false (n+1) U.val.1
  have hh := exists_cirFluxJetPivots (T := T) hν hr true n U.val.2
  have h₀ : N[false,n+1] U.val.1 ≤ B[n] U :=
    le_max_left (N[false,n+1] U.val.1) (N[true,n] U.val.2)
  have h₁ : N[true,n] U.val.2 ≤ B[n] U :=
    le_max_right (N[false,n+1] U.val.1) (N[true,n] U.val.2)
  have l := hl.choose_spec.choose_spec
  have r := hh.choose_spec.choose_spec
  have ha := pivotAgreement hν hr (U := U) l.2.2 r.2.2
  exact ⟨hl.choose,hl.choose_spec.choose,hh.choose,hh.choose_spec.choose,
    IsCIRTwoWeightPivotJet.of_zero_agreement hν hr (l.1.enlarge h₀) (r.1.enlarge h₁)
      (fun i => (ha i).mono fun _ ht => ht.1),
    IsCIRTwoWeightPivotJet.of_zero_agreement hν hr (l.2.1.enlarge h₀) (r.2.1.enlarge h₁)
      (fun i => (ha i).mono fun _ ht => ht.2),l.2.2,r.2.2⟩

end DufetelleMath.MathematicalFinance
