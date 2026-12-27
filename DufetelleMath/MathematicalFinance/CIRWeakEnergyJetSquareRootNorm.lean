/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetSquareRootFibre

/-! Uniform budget for every price coordinate of the square-root energy jet. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformTimePriceSpaceEnergyGroup cirUniformTimePriceSpaceEnergySpace
  cirUniformTimePriceSpaceGroup cirUniformTimePriceSpaceNormedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "ν₀" => zero_lt_one.trans hν
local notation "Y[" n "]" => cirWeakEnergyJet hν hr hT heavy n
local notation "Z[" n "," j "," u "]" => fun k => (cirEnergyJetCoord hν hr hT heavy n k j u).val.2
local notation "K" => max (Real.sqrt (2*(if heavy then ν+1 else ν)/rate + 4/rate^2)) (Real.sqrt (ν/rate))

local notation "J" => cirWeakEnergyJetSquareRootFibre hν hr hT heavy

private theorem norm_jet_index {I X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : ℕ) (A B : I → X →L[ℝ] Y) (P : WeakFiniteJetPackage s A B)
    (_ : NormedAddCommGroup (P.carrier : Type)) (u : P.carrier) (i : Fin (s+1)) : ‖u.val i‖ ≤ ‖u.val‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero u.val i

private theorem norm_energy_index {G : ℤ → Type} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, NormedSpace ℝ (G j)] (M : Submodule ℝ (lp G ⊤)) (u : M) (j : ℤ) :
    ‖u.val j‖ ≤ ‖u‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero u.val j

local notation "U[" j "]" => cirClosedEnergyGraph_component ν rate
  (cirEnergyMeasure ν rate (j : ℝ) heavy) 0

local notation "M" => cirUniformTimeEnergyFamily ν₀ hr hT heavy

set_option linter.defProp false in
private noncomputable def norm_single_order (s : ℕ) :=
  @norm_jet_index _ _ _ (_) (_) (_) (_) s _ _ _
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT heavy s)

attribute [local instance] cirUniformTimeEnergyGraphGroup cirUniformTimeEnergyGraphSpace

set_option linter.defProp false in
private noncomputable def norm_single_center :=
  @norm_energy_index
    (fun j => (timeContinuousImageGraph hT U[j] : Type))
    (fun j => (timeContinuousImageGraph hT U[j]).normedAddCommGroup)
    (fun j => (timeContinuousImageGraph hT U[j]).normedSpace)
    M

/-- Each local energy coordinate is dominated by the uniform physical jet norm. -/
theorem norm_cirEnergyJetCoord_le (s : ℕ) (u : Y[s]) (j : ℤ) (i : Fin (s+1)) :
    ‖cirEnergyJetCoord hν hr hT heavy s i j u‖ ≤ cirEnergyJetNorm hν hr hT heavy s u :=
  (norm_single_center hν hr hT heavy (u.val.val i) j).trans (norm_single_order hν hr hT heavy s u i)

private theorem norm_energyField_le (s : ℕ) (u : Y[s]) (j : ℤ) (i : Fin (s+1)) :
    ‖Z[s,j,u] i‖ ≤ cirEnergyJetNorm hν hr hT heavy s u :=
  (le_max_right _ _ : ‖Z[s,j,u] i‖ ≤ ‖cirEnergyJetCoord hν hr hT heavy s i j u‖).trans
    (norm_cirEnergyJetCoord_le hν hr hT heavy s u j i)

/-- No loss in derivative order or localization is needed in the fibre budget. -/
theorem norm_cirWeakEnergyJetSquareRootFibre_le (s : ℕ) (u : Y[s]) (j : ℤ) (k : Fin (s+2)) :
    ‖J s u j k‖ ≤ K*cirEnergyJetNorm hν hr hT heavy s u :=
  norm_cirSquareRootFibreBochnerJet_le τ hν hr (j : ℝ) heavy s Z[s,j,u]
    (norm_energyField_le hν hr hT heavy s u j) k

end DufetelleMath.MathematicalFinance
