/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProductPivotSections
import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction

/-! The restriction from the heavy to the light pivot commutes with the
factor-valued price realization. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable (ν rate : ℝ)
local notation "γ[" b "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if b then 1+y else 1))
local notation "H[" b "]" => (Lp ℝ 2 γ[b] : Type)

private theorem factorFibreMeasure_le : γ[false] ≤ (1 : ℝ≥0∞) • γ[true] := by
  rw [one_smul]
  apply withDensity_mono
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hy)

/-- The unweighted gamma fibre sees the same field as the heavy fibre. -/
noncomputable def cirFactorFibreRestrictHeavy : H[true] →L[ℝ] H[false] :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (factorFibreMeasure_le ν rate)

theorem cirFactorFibreRestrictHeavy_ae (u : H[true]) :
    cirFactorFibreRestrictHeavy ν rate u =ᵐ[γ[false]] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (factorFibreMeasure_le ν rate) u

/-- Heavy-to-light restriction on the factor variable is a contraction. -/
theorem norm_cirFactorFibreRestrictHeavy_le : ‖cirFactorFibreRestrictHeavy ν rate‖ ≤ 1 := by
  unfold cirFactorFibreRestrictHeavy
  simpa only [ENNReal.toReal_one,Real.one_rpow] using
    (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top
      (factorFibreMeasure_le ν rate))

variable {ν rate} (hν : 1 < ν) (hr : 0 < rate) (i : ℝ)
local notation "μ[" b "]" => cirEnergyMeasure ν rate i b
local notation "P[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight i)
local notation "S[" b "]" => cirProductPivotSections hν hr i b
local notation "R" => cirFactorFibreRestrictHeavy ν rate

include hν hr in
private theorem productPivotMeasure_le : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
  rw [cirLightEnergyMeasure_eq_prod,one_smul]
  exact cirLightMeasure_le hν hr i true

/-- The spatial contraction underlying the two normalized flux coordinates. -/
noncomputable def cirProductPivotRestrictHeavy : P[true] →L[ℝ] P[false] :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (productPivotMeasure_le hν hr i)

theorem cirProductPivotRestrictHeavy_ae (u : P[true]) :
    cirProductPivotRestrictHeavy hν hr i u =ᵐ[μ[false]] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (productPivotMeasure_le hν hr i) u

/-- Any light representative of the heavy pivot has the restricted factor
sections at Lebesgue almost every price. -/
theorem cirProductPivotSections_restrictHeavy_of_ae (u : P[true]) (v : P[false])
    (he : v =ᵐ[μ[false]] u) :
    ∀ᵐ x ∂volume, R (S[true] u x) = S[false] v x := by
  let _ : IsFiniteMeasure γ[false] := cirFactorEnergyMeasure_finite hν hr false
  have hw : Continuous (cirPriceBandWeight i) := by unfold cirPriceBandWeight; fun_prop
  have hac : volume ≪ w := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hf : γ[false] ≪ γ[true] := Measure.absolutelyContinuous_of_le_smul (factorFibreMeasure_le ν rate)
  have he' : ∀ᵐ x ∂w, (fun y => v (x,y)) =ᵐ[γ[false]] fun y => u (x,y) :=
    Measure.ae_ae_of_ae_prod he
  apply hac.ae_le
  filter_upwards [cirProductPivotSections_apply_ae hν hr i true u,
    cirProductPivotSections_apply_ae hν hr i false v,he'] with x hu hv hx
  exact Lp.ext ((cirFactorFibreRestrictHeavy_ae ν rate (S[true] u x)).trans
    ((hf.ae_eq hu).trans (hv.trans hx).symm))

/-- Taking sections commutes with the native spatial restriction. -/
theorem cirProductPivotSections_restrictHeavy_ae (u : P[true]) :
    ∀ᵐ x ∂volume, R (S[true] u x) = S[false] (cirProductPivotRestrictHeavy hν hr i u) x :=
  cirProductPivotSections_restrictHeavy_of_ae hν hr i u _
    (cirProductPivotRestrictHeavy_ae hν hr i u)

end DufetelleMath.MathematicalFinance
