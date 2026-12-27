/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootFibreCenter

/-! The two physical square-root observations are independent of the price center. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformTimeEnergyGraphGroup cirUniformTimeEnergyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)

local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "S[" j "]" => cirProductPivotSections hν hr (j : ℝ) heavy
local notation "L[" j "]" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "X[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 1
local notation "U[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "V[" j "]" => (cirClosedEnergyGraph ν rate μ[j] : Type)
local notation "ν₀" => zero_lt_one.trans hν
local notation "c" => Real.sqrt (ν/rate)
local notation "A[" i "," j "]" => cirClosedEnergyGraph_changeCenter ν₀ hr (i : ℝ) (j : ℝ) heavy

private theorem cirSquareRootFibre_center_of_eq (i j : ℝ)
    [IsLocallyFiniteMeasure μ[i]] [IsLocallyFiniteMeasure μ[j]]
    (u : V[i]) (v : V[j]) (hu : u = A[j,i] v) :
    (S[i] (L[i] u) =ᵐ[volume] S[j] (L[j] v)) ∧
    (S[i] (c • X[i] u) =ᵐ[volume] S[j] (c • X[j] v)) := by
  subst u
  exact cirSquareRootFibre_changeCenter_ae hν hr heavy i j v

variable [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G[" j "]" => timeContinuousImageGraph hT U[j]
local notation "Y" => cirUniformTimeEnergyFamily ν₀ hr hT heavy

private theorem uniformCenterMap
    {E : ℤ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (A : ∀ i j, E i →L[ℝ] E j) (Y' : Submodule ℝ (lp E ⊤))
    (hy : Y' = uniformCompatibleFamily A) (g : Y') (i j : ℤ) :
    A j i (g.val j) = g.val i :=
  (mem_uniformCompatibleFamily_iff A g.val).mp (hy ▸ g.prop) j i

-- The family submodule here uses the exact instance fields of the time graph.
set_option maxHeartbeats 480000 in
private theorem cirTimeEnergyCenterMap (hν' : 0 < ν)
    (g : cirUniformTimeEnergyFamily hν' hr hT heavy) (i j : ℤ) :
    cirTimeEnergy_changeCenter hν' hr hT heavy j i (g.val j) = g.val i := by
  have h := @uniformCenterMap (fun j => (G[j] : Type))
    (fun j => (G[j]).normedAddCommGroup) (fun j => (G[j]).normedSpace)
    (cirTimeEnergy_changeCenter hν' hr hT heavy) (cirUniformTimeEnergyFamily hν' hr hT heavy)
  exact h rfl g i j

/-- At almost every time both square-root observations of the uniform family
are unchanged across the two price centers. -/
theorem cirUniformTimeEnergyFamily_squareRootFibre_center_ae (g : Y) (i j : ℤ) :
    ∀ᵐ t ∂τ, (S[i] (L[i] ((g.val i).val.2 t)) =ᵐ[volume] S[j] (L[j] ((g.val j).val.2 t))) ∧
      (S[i] (c • X[i] ((g.val i).val.2 t)) =ᵐ[volume] S[j] (c • X[j] ((g.val j).val.2 t))) := by
  have he := cirTimeEnergyCenterMap hr hT heavy ν₀ g i j
  have he' : (A[j,i]).compLpL 2 τ (g.val j).val.2 = (g.val i).val.2 :=
    congrArg (fun z : G[i] => z.val.2) he
  filter_upwards [(A[j,i]).coeFn_compLpL (g.val j).val.2] with t ht
  have ht' : (g.val i).val.2 t = A[j,i] ((g.val j).val.2 t) :=
    (congrArg (fun f : Lp V[i] 2 τ => f t) he').symm.trans ht
  exact cirSquareRootFibre_center_of_eq hν hr heavy i j ((g.val i).val.2 t) ((g.val j).val.2 t) ht'

end DufetelleMath.MathematicalFinance
