/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2SectionEquiv
import DufetelleMath.MathematicalFinance.CIRFactorFibreRestriction
import DufetelleMath.MathematicalFinance.CIRSquareRootFibreCenter

/-! Reconstruction of physical CIR pivots from their price-indexed factor sections. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "H[" w "]" => (Lp ℝ 2 γ[w] : Type)
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "F[" j "," w "]" => (Lp H[w] 2 ω[j] : Type)
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "R" => cirFactorFibreRestrictHeavy ν rate

/-- The factor sections reconstruct a joint pivot with exactly the same norm. -/
noncomputable def cirFibrePivotInverse (j : ℝ) (heavy : Bool) :
    F[j,heavy] ≃ₗᵢ[ℝ] P[j,heavy] := by
  let _ : IsFiniteMeasure γ[heavy] := cirFactorEnergyMeasure_finite hν hr heavy
  exact (productL2SectionLinearIsometryEquiv ω[j] γ[heavy]).symm

local notation "I[" j "," w "]" => cirFibrePivotInverse hν hr j w

/-- Reconstruction retains the supplied price and factor representatives almost everywhere. -/
theorem cirFibrePivotInverse_apply_ae (j : ℝ) (heavy : Bool) (f : F[j,heavy]) :
    ∀ᵐ x ∂ω[j], (fun y => I[j,heavy] f (x,y)) =ᵐ[γ[heavy]] fun y => f x y := by
  let _ : IsFiniteMeasure γ[heavy] := cirFactorEnergyMeasure_finite hν hr heavy
  exact productL2SectionLinearIsometryEquiv_symm_ae ω[j] γ[heavy] f

theorem cirProductPivotSections_cirFibrePivotInverse (j : ℝ) (heavy : Bool) (f : F[j,heavy]) :
    S[j,heavy] (I[j,heavy] f) = f := by
  let _ : IsFiniteMeasure γ[heavy] := cirFactorEnergyMeasure_finite hν hr heavy
  exact (productL2SectionLinearIsometryEquiv ω[j] γ[heavy]).apply_symm_apply f

theorem cirFibrePivotInverse_cirProductPivotSections (j : ℝ) (heavy : Bool) (u : P[j,heavy]) :
    I[j,heavy] (S[j,heavy] u) = u :=
  (S[j,heavy]).injective (cirProductPivotSections_cirFibrePivotInverse hν hr j heavy _)

private theorem eq_cirFibrePivotInverse_of_sections (j : ℝ) (heavy : Bool)
    (u : P[j,heavy]) (f : F[j,heavy]) (he : S[j,heavy] u =ᵐ[volume] f) :
    u = I[j,heavy] f := by
  apply (S[j,heavy]).injective
  rw [cirProductPivotSections_cirFibrePivotInverse]
  exact Lp.ext ((withDensity_absolutelyContinuous _ _).ae_eq he)

/-- Two price bands carrying the same factor sections reconstruct the same physical
pivot almost everywhere for the first band measure. -/
theorem cirFibrePivotInverse_center_ae (i j : ℝ) (heavy : Bool)
    (f : F[i,heavy]) (g : F[j,heavy]) (he : f =ᵐ[volume] g) :
    I[i,heavy] f =ᵐ[μ[i,heavy]] I[j,heavy] g := by
  have hμ := cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr j i heavy
  let v : P[i,heavy] := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμ (I[j,heavy] g)
  have hv : v =ᵐ[μ[i,heavy]] I[j,heavy] g :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμ _
  have hs := cirProductPivotSections_eq_of_eq_ae hν hr heavy i j v (I[j,heavy] g) hv
  rw [cirProductPivotSections_cirFibrePivotInverse] at hs
  have h := eq_cirFibrePivotInverse_of_sections hν hr i heavy v f (hs.trans he.symm)
  exact h ▸ hv

/-- Restricting factor sections before reconstruction agrees with restricting the
joint pivot to the light measure. -/
theorem cirFibrePivotInverse_restrictHeavy_ae (i : ℝ) (f₀ : F[i,false]) (f₁ : F[i,true])
    (he : R ∘ f₁ =ᵐ[volume] f₀) :
    I[i,false] f₀ =ᵐ[μ[i,false]] I[i,true] f₁ := by
  let v := cirProductPivotRestrictHeavy hν hr i (I[i,true] f₁)
  have hs := cirProductPivotSections_restrictHeavy_ae hν hr i (I[i,true] f₁)
  rw [cirProductPivotSections_cirFibrePivotInverse] at hs
  have hse : R ∘ f₁ =ᵐ[volume] S[i,false] v := hs
  have h := eq_cirFibrePivotInverse_of_sections hν hr i false v f₀ (hse.symm.trans he)
  have hv : v =ᵐ[μ[i,false]] I[i,true] f₁ :=
    cirProductPivotRestrictHeavy_ae hν hr i (I[i,true] f₁)
  exact h ▸ hv

end DufetelleMath.MathematicalFinance
