/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxLoad
import Foundations.Analysis.DiagonalOrbitEquivalence

/-! The conjugated flux pair defines a bounded time-dependent load on
either of the two fixed dual spaces. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) heavy)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "μ" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ

noncomputable def cirMovingFluxPath (t : Θ) : H × H →L[ℝ] Y :=
  cirMovingFluxLoad hν hr j heavy (d t) (R-L*t)

local notation "F" => cirMovingFluxPath (a₀ := a₀) (a₁ := a₁) (r := r) (ξ := ξ) hν hr j heavy d

include hT' s in
theorem norm_cirMovingFluxPath_le (t : Θ) :
    ‖F t‖ ≤ cirMovingFluxLoadBudget ν rate B := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact norm_cirMovingFluxLoad_le hν hr j heavy (d t) (R-L*t) ht.1.le ht.2.2.2

include hT in
theorem continuous_cirMovingFluxPath_apply (h : HasCIRMovingPricePath s d) (u : H × H) :
    Continuous (fun t => F t u) :=
  continuous_cirMovingFluxLoad_apply hν hr j heavy h ⟨0,le_rfl,hT⟩
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)) u

include hT' in
theorem exists_cirMovingFluxTimeMap (h : HasCIRMovingPricePath s d) :
    ∃ B₀ : Lp (H × H) 2 τ →L[ℝ] Lp Y 2 τ,
      ∀ f, B₀ f =ᵐ[τ] fun t => F (projIcc 0 T hT t) (f t) :=
  exists_orbitTimeAction hT F (continuous_cirMovingFluxPath_apply hν hr j heavy s d hT h)
    (norm_cirMovingFluxPath_le hν hr j heavy s d hT')

end DufetelleMath.MathematicalFinance
