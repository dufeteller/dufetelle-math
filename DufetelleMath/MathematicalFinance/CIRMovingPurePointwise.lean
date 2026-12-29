/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPairedCombination
import DufetelleMath.MathematicalFinance.CIRPurePointwise

/-! Joint pointwise realization of moving sources in the physical price and factor variables. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
variable {ν rate T : ℝ} {hν : 1 < ν} {hr : 0 < rate} {hT : 0 ≤ T}
local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "D[" s "," z "]" => cirScalarBochnerJet hT s z
variable {α : C(Icc (0:ℝ) T,ℝ)} {hα : ∀ t, α t ≤ rate/4}
local notation "G[" b "]" => cirMovingRootFibrePath hν hr α hα b
local notation "π₀" => projIcc 0 T hT

theorem cirProductPivotSections_movingRoot_ae {j : ℝ} {heavy : Bool}
    (t : Icc (0:ℝ) T) (v : P[j,heavy]) {a : ℝ → ℝ} (ha : Measurable a)
    (h : ∀ᵐ x ∂volume, S[j,heavy] v x = a x • G[heavy] t) :
    ∀ᵐ z ∂μ[j,heavy], v z = a z.1 * (Real.exp (α t*z.2/2)*Real.sqrt z.2) := by
  let _ : IsFiniteMeasure γ[heavy] := cirFactorEnergyMeasure_finite hν hr heavy
  have hac : ω[j] ≪ volume := withDensity_absolutelyContinuous _ _
  have hx : ∀ᵐ x ∂ω[j], S[j,heavy] v x = a x • G[heavy] t := hac.ae_le h
  have hm : Measurable (fun z : ℝ × ℝ => a z.1 * (Real.exp (α t*z.2/2)*Real.sqrt z.2)) :=
    (ha.comp measurable_fst).mul (by fun_prop)
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ =>
    v z = a z.1 * (Real.exp (α t*z.2/2)*Real.sqrt z.2))
    (measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable hm)).mpr
  filter_upwards [hx,cirProductPivotSections_apply_ae hν hr j heavy v] with x he hs
  have hg : G[heavy] t =ᵐ[γ[heavy]] fun y => Real.exp (α t*y/2)*Real.sqrt y :=
    cirMovingRootFibre_ae hν hr heavy (hα t)
  filter_upwards [hs,Lp.coeFn_smul (a x) (G[heavy] t),hg] with y h₁ h₂ h₃
  rw [← h₁,he,h₂,Pi.smul_apply,smul_eq_mul,h₃]

theorem IsCIRMovingPurePivotSource.pointwise_ae {heavy : Bool} {s : ℕ}
    {z : cirScalarBochnerJetDomain hT s} {b c : B} {u : Y[heavy]}
    (h : IsCIRMovingPurePivotSource hν hr hT α hα heavy s z b c u)
    (hb : ∀ t, Measurable (b 0 t)) (hc : ∀ t, Measurable (c 0 t)) (i : ℤ) :
    ∀ᵐ t ∂τ, ∀ᵐ θ ∂μ[(i : ℝ),heavy], u i 0 t θ =
      (b 0 t θ.1 * D[s,z] i 1 t θ.1 + c 0 t θ.1 * D[s,z] i 0 t θ.1) *
        (Real.exp (α (π₀ t)*θ.2/2)*Real.sqrt θ.2) := by
  filter_upwards [h i] with t ht
  exact cirProductPivotSections_movingRoot_ae (hν:=hν) (hr:=hr) (hα:=hα) (π₀ t)
    (u i 0 t) (a:=fun x => b 0 t x * D[s,z] i 1 t x + c 0 t x * D[s,z] i 0 t x)
    (((hb t).mul (Lp.stronglyMeasurable _).measurable).add
      ((hc t).mul (Lp.stronglyMeasurable _).measurable)) ht

end DufetelleMath.MathematicalFinance
