/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltCoordinates
import DufetelleMath.MathematicalFinance.CIRMixedGraphExchange

/-! Dense range of the inverse tilt on both energy graphs. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
variable (α : ℝ) (ha : 0 ≤ α)
local notation "D" => cirPivotInverseTilt hν (rate := rate) j heavy α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr j heavy α ha
local notation "G" => cirMovingClosedVerticalGradient hν hr j heavy α
local notation "Z" => cirMovingClosedVerticalGradient hν hr j heavy (-α)

local notation "U" => cirInteriorTestOnGraph ν rate μe

/-- All smooth interior tests have a preimage under the inverse tilt.
The growing exponential only acts on a compactly supported test. -/
theorem cirInteriorTest_mem_range_inverseTilt (f : cirInteriorTests) :
    U f ∈ Set.range (T) := by
  let b (y : ℝ) := Real.exp (α/2*y)
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  let g : cirInteriorTests :=
    ⟨fun z => b z.2*f.val z,(hb.comp contDiff_snd).mul f.prop.1,
      f.prop.2.1.mul_left,tsupport_mul_subset_right.trans f.prop.2.2⟩
  have he (v : cirInteriorTests) : S (U v) =ᵐ[μe] v.val :=
    cirClosedEnergyGraph_component_on_test ν rate μe 0 v
  refine ⟨U g,cirClosedEnergyGraph_state_injective hν hr j heavy ?_⟩
  rw [cirEnergyGraph_inverseTilt_state]
  apply Lp.ext
  filter_upwards [cirPivotInverseTilt_ae hν j heavy α ha (S (U g)),he f,he g] with z ht hf hg
  rw [ht,hg,hf]
  change Real.exp (-α/2*z.2) * (Real.exp (α/2*z.2)*f.val z) = f.val z
  rw [← mul_assoc,← Real.exp_add,show -α/2*z.2+α/2*z.2 = 0 by ring,Real.exp_zero,one_mul]

theorem denseRange_cirEnergyGraph_inverseTilt : DenseRange (T) := by
  intro u
  refine closure_mono ?_ (denseRange_cirInteriorTestOnGraph ν rate μe u)
  rintro _ ⟨f,rfl⟩
  exact cirInteriorTest_mem_range_inverseTilt hν hr j heavy α ha f

end DufetelleMath.MathematicalFinance
