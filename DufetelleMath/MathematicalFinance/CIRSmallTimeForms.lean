/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointTimeForm
import DufetelleMath.MathematicalFinance.CIRVerticalTimeForm
import DufetelleMath.MathematicalFinance.CIRSmallBandCorrection
import DufetelleMath.MathematicalFinance.CIRVerticalField
import DufetelleMath.MathematicalFinance.CIRPerturbedFreeze

/-! Small analytic variations of the physical time forms. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "F" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (F × F × F)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z₀" => (ℝ × ℝ)
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false

local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "Small" => HasCIRSmallBandCorrection (ν := ν) (rate := rate) j
local notation "Cap" => cirPerturbedVerticalFluxConstant ν rate
local notation "Dir" => (cirFactorDirections T₀ : Type)

theorem hasCIRSmallBandCorrection_vertical (g : D →L[ℝ] Dir) :
    Small (fun y i => IsCIRVerticalTimeForm hν hr ξ j (g y) i) 0 := by
  intro ε hε
  obtain ⟨η,hη,hb⟩ := exists_cirExtraTolerance hν hr (le_refl 0) hε
  have hc : 0 ≤ Cap := by
    have := zero_le_one.trans hν.le
    unfold cirPerturbedVerticalFluxConstant
    positivity
  have ht : Tendsto g (𝓝 0) (𝓝 0) := (map_zero g) ▸
    (show Tendsto g (𝓝 0) (𝓝 (g 0)) from g.continuous.continuousAt)
  refine (ht.eventually (eventually_cirVerticalFieldBudget ξ hη)).mono fun y hy => ?_
  refine ⟨_,?_,hasCIRBandCorrection_vertical hν hr ξ j g (g.analyticAt y)⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hy hc).trans (hb.2.trans (by linarith))

local notation "R" => (Θ → ℝ → ℝ)
local notation "Sc" => (D → Θ → ℝ → ℝ)
local notation "M" => (D → Θ → Z₀ → ℝ)
local notation "Cost" => cirJointCurrentBudget ν rate

theorem hasCIRSmallBandCorrection_joint {a K : ℝ} {q c d : R}
    {w w' p p' : Sc} {b e k l : M} {x : D} (hK : 0 ≤ K)
    (hs : HasCIRBandScore (ν := ν) (rate := rate) j q K)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∃ δ, δ ≤ Cost K*ε ∧
      HasCIRJointIncrementAction j hν hr a q c d w w' p p' b e k l y K δ) :
    Small (fun y i => IsCIRJointTimeForm hν hr j a (q i) (c i) (d i)
      (w y i) (w' y i) (p y i) (p' y i) (b y i) (e y i) (k y i) (l y i)) x := by
  intro ε hε
  obtain ⟨η,hη,hb⟩ := exists_cirJointCurrentTolerance ν rate hK hε
  refine (h _ hη).mono fun y hy => ?_
  obtain ⟨δ,hδ,hI⟩ := hy
  exact ⟨δ,hδ.trans (by linarith),HasCIRJointIncrementAction.bandCorrection hν hr j hI hs⟩

end DufetelleMath.MathematicalFinance
