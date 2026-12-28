/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxWeightRestriction
import DufetelleMath.MathematicalFinance.CIRBochnerFluxPriceDerivative
import Foundations.Analysis.BoundedBochnerPair

/-! Pairing physical flux components commutes with center changes, weight
restriction and weak price differentiation. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)

private theorem pairRestrict_of_ae {α : Type*} [MeasurableSpace α] {μ σ : Measure α}
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : σ ≤ C • μ)
    (u v : Lp (Lp ℝ 2 μ) 2 τ) (u' v' : Lp (Lp ℝ 2 σ) 2 τ)
    (hu : ∀ᵐ t ∂τ, u t =ᵐ[σ] u' t) (hv : ∀ᵐ t ∂τ, v t =ᵐ[σ] v' t) :
    let R := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hC hμ
    (R.prodMap R).compLpL 2 τ (bochnerPair u v) = bochnerPair u' v' := by
  intro R
  apply Lp.ext
  filter_upwards [(R.prodMap R).coeFn_compLpL (bochnerPair u v),
    bochnerPair_ae u v,bochnerPair_ae u' v',hu,hv] with t ht ht₁ ht₂ h₁ h₂
  have he₁ : R (u t) = u' t :=
    Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ (u t)).trans h₁)
  have he₂ : R (v t) = v' t :=
    Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ (v t)).trans h₂)
  exact ht.trans ((congrArg (R.prodMap R) ht₁).trans
    ((congrArg₂ Prod.mk he₁ he₂).trans ht₂.symm))

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i : ℝ) b
local notation "X[" i "," b "]" => (Lp (Lp ℝ 2 μ[i,b]) 2 τ : Type)

/-- The two physical components agree between integer price centers,
so their normalized flux pair is a compatible family. -/
theorem cirBochnerFluxData_changeCenter_bochnerPair (heavy : Bool) (i j : ℤ)
    (ui vi : X[i,heavy]) (uj vj : X[j,heavy])
    (hu : ∀ᵐ t ∂τ, ui t =ᵐ[μ[i,heavy]] uj t) (hv : ∀ᵐ t ∂τ, vi t =ᵐ[μ[i,heavy]] vj t) :
    cirBochnerFluxData_changeCenter (zero_lt_one.trans hν) hr heavy i j (bochnerPair ui vi) =
      bochnerPair uj vj := by
  have h := cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr (i : ℝ) (j : ℝ) heavy
  have hac := Measure.absolutelyContinuous_of_le_smul h
  exact pairRestrict_of_ae ENNReal.ofReal_ne_top h ui vi uj vj
    (hu.mono fun _ h' => hac.ae_eq h') (hv.mono fun _ h' => hac.ae_eq h')

/-- Agreement of both components in the light measure identifies the
restriction of the full heavy flux pair. -/
theorem cirBochnerFluxData_restrictHeavy_bochnerPair (i : ℤ)
    (u₁ v₁ : X[i,true]) (u₀ v₀ : X[i,false])
    (hu : ∀ᵐ t ∂τ, u₀ t =ᵐ[μ[i,false]] u₁ t) (hv : ∀ᵐ t ∂τ, v₀ t =ᵐ[μ[i,false]] v₁ t) :
    cirBochnerFluxData_restrictHeavy hν hr (i : ℝ) (bochnerPair u₁ v₁) =
      bochnerPair u₀ v₀ := by
  have h : μ[i,false] ≤ (1 : ℝ≥0∞) • μ[i,true] := by
    rw [cirLightEnergyMeasure_eq_prod,one_smul]
    exact cirLightMeasure_le hν hr (i : ℝ) true
  exact pairRestrict_of_ae ENNReal.one_ne_top h u₁ v₁ u₀ v₀
    (hu.mono fun _ h' => h'.symm) (hv.mono fun _ h' => h'.symm)

/-- The two componentwise weak price derivatives assemble on a common
full-measure set of dates. -/
theorem cirBochnerFluxHasWeakPriceDerivative_bochnerPair (i : ℤ) (heavy : Bool)
    (u v uₓ vₓ : X[i,heavy])
    (hu : ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) heavy (u t) (uₓ t))
    (hv : ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) heavy (v t) (vₓ t)) :
    cirBochnerFluxHasWeakPriceDerivative (i : ℝ) heavy (bochnerPair u v) (bochnerPair uₓ vₓ) := by
  filter_upwards [bochnerPair_ae u v,bochnerPair_ae uₓ vₓ,hu,hv] with t ht htₓ hu' hv'
  rw [ht,htₓ]
  exact ⟨hu',hv'⟩

end DufetelleMath.MathematicalFinance
