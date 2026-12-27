/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibrePivotInverse
import DufetelleMath.MathematicalFinance.CIRTwoWeightFibreProduct

/-! Reconstruction in the joint pivot at almost every date without loss of norm. -/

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

variable {τ : Measure ℝ}
local notation "I[" j "," w "]" => cirFibrePivotInverse hν hr j w

/-- Inverse factor sections applied in square time. -/
noncomputable def cirFibrePivotTimeInverse (j : ℝ) (heavy : Bool) :=
  (I[j,heavy]).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 τ

local notation "L[" j "," w "]" => cirFibrePivotTimeInverse (τ := τ) hν hr j w

theorem cirFibrePivotTimeInverse_ae (j : ℝ) (heavy : Bool) (f : Lp F[j,heavy] 2 τ) :
    L[j,heavy] f =ᵐ[τ] fun t => I[j,heavy] (f t) :=
  (I[j,heavy]).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f

/-- Inverse sections preserve the norm on the entire price-time band. -/
theorem norm_cirFibrePivotTimeInverse (j : ℝ) (heavy : Bool) (f : Lp F[j,heavy] 2 τ) :
    ‖L[j,heavy] f‖ = ‖f‖ := by
  have he : ∀ᵐ t ∂τ, ‖L[j,heavy] f t‖ = ‖f t‖ := by
    filter_upwards [cirFibrePivotTimeInverse_ae hν hr j heavy f] with t ht
    rw [ht,(I[j,heavy]).norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ ht => ht.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ ht => ht.ge))

/-- The factor observation of the reconstructed pivot returns the original section. -/
theorem cirFibrePivotTimeInverse_section_ae (j : ℝ) (heavy : Bool) (f : Lp F[j,heavy] 2 τ) :
    ∀ᵐ t ∂τ, S[j,heavy] (L[j,heavy] f t) = f t := by
  filter_upwards [cirFibrePivotTimeInverse_ae hν hr j heavy f] with t ht
  rw [ht,cirProductPivotSections_cirFibrePivotInverse]

/-- Joint representatives at two centers agree for almost every date. -/
theorem cirFibrePivotTimeInverse_center_ae (i j : ℝ) (heavy : Bool)
    (f : Lp F[i,heavy] 2 τ) (g : Lp F[j,heavy] 2 τ)
    (he : ∀ᵐ t ∂τ, f t =ᵐ[volume] g t) :
    ∀ᵐ t ∂τ, L[i,heavy] f t =ᵐ[μ[i,heavy]] L[j,heavy] g t := by
  filter_upwards [cirFibrePivotTimeInverse_ae hν hr i heavy f,
    cirFibrePivotTimeInverse_ae hν hr j heavy g,he] with t ht et ht'
  filter_upwards [cirFibrePivotInverse_center_ae hν hr i j heavy _ _ ht'] with z hz
  exact (congrArg (fun p : P[i,heavy] => p z) ht).trans
    (hz.trans (congrArg (fun p : P[j,heavy] => p z) et.symm))

/-- The weight restriction commutes with reconstruction in square time. -/
theorem cirFibrePivotTimeInverse_restrictHeavy_ae (i : ℝ)
    (f₀ : Lp F[i,false] 2 τ) (f₁ : Lp F[i,true] 2 τ)
    (he : ∀ᵐ t ∂τ, R ∘ f₁ t =ᵐ[volume] f₀ t) :
    ∀ᵐ t ∂τ, L[i,false] f₀ t =ᵐ[μ[i,false]] L[i,true] f₁ t := by
  filter_upwards [cirFibrePivotTimeInverse_ae hν hr i false f₀,
    cirFibrePivotTimeInverse_ae hν hr i true f₁,he] with t ht et ht'
  filter_upwards [cirFibrePivotInverse_restrictHeavy_ae hν hr i _ _ ht'] with z hz
  exact (congrArg (fun p : P[i,false] => p z) ht).trans
    (hz.trans (congrArg (fun p : P[i,true] => p z) et.symm))

end DufetelleMath.MathematicalFinance
