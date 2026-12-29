/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMomentExpansion
import DufetelleMath.MathematicalFinance.CIRMovingTimeWindow

/-! The physical moment expansion on every positive initial interval of the common linear time window. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : CIRMovingSurfaceAt a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ

noncomputable def cirMovingInitialTilt (a₀ a₁ r B ξ : ℝ) : C(Θ,ℝ) :=
  ⟨fun t => cirMovingPrincipalRadius hν hr a₀ a₁ r -
    cirMovingCommonSpeed hν hr a₀ a₁ r B ξ * t.val,
    continuous_const.sub (continuous_const.mul continuous_subtype_val)⟩

local notation "α" => cirMovingInitialTilt (T := T) hν hr a₀ a₁ r B ξ

include s in
theorem cirMovingInitialTilt_lower (ht : T ≤ T₀) (t : Θ) : R/2 ≤ α t :=
  (cirMovingCommonTilt_range hν hr s t.2.1 (t.2.2.trans ht)).2.1

include s in
theorem cirMovingInitialTilt_pos : 0 < R/2 :=
  half_pos (cirMovingPrincipalRadius_range hν hr s.positive
    ((s.bounds 0).1.trans (s.bounds 0).2) s.gap).1

variable [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]

theorem cirMovingInitialExpansion (hT : 0 < T) (ht : T ≤ T₀) (n : ℕ) (hs : 2 ≤ n+1) :
    HasCIRMovingMomentExpansion hT α (cirMovingInitialTilt_pos hν hr s)
      (cirMovingInitialTilt_lower hν hr s ht) hν hr n hs :=
  cirMovingMomentExpansion hT α (cirMovingInitialTilt_pos hν hr s)
    (cirMovingInitialTilt_lower hν hr s ht) hν hr n hs

end DufetelleMath.MathematicalFinance
