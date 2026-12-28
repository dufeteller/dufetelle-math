/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryCommonGarding

/-! A positive common variance threshold for the stationary CIR Gårding forms. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The two smallness bounds use a shared factor margin. The price margin
comes from the centered or the unprojected physical equation. -/
noncomputable def cirStationaryGardingVarianceCap (ν rate ξ r D₀ R₀ L₀ : ℝ) (centered : Bool) : ℝ :=
  let x := if centered then (1-r)/2*((ν-1)/ν) else (1-r)/2
  let y := (1-r)/2*ξ^2
  let C₀ := R₀*|ξ| *Real.sqrt (rate/ν)
  let H₀ := (D₀*rate/ν+C₀*rate)/2
  let H₁ := if centered then L₀^2*(rate/ν)/(4*(x/4))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/2))
    else L₀^2*(rate/ν)/(4*(x/2))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/4))
  let H₂ := L₀*((rate/ν)*D₀+rate*C₀)
  ((y/2)/(4*(4/rate^2)*(H₀+H₁+H₂+1)))^2

/-- Both definitions give a positive threshold under the physical Gårding hypotheses. -/
theorem cirStationaryGardingVarianceCap_pos {ν rate ξ r D₀ R₀ L₀ : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hR : r < 1)
    (hD₀ : 0 ≤ D₀) (hR₀ : 0 ≤ R₀) (hL₀ : 0 ≤ L₀) (centered : Bool) :
    0 < cirStationaryGardingVarianceCap ν rate ξ r D₀ R₀ L₀ centered := by
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  have hν₁ : 0 < ν-1 := sub_pos.mpr hν
  have hR₁ : 0 < 1-r := sub_pos.mpr hR
  cases centered <;> simp only [cirStationaryGardingVarianceCap,Bool.false_eq_true,ite_false,ite_true] <;> positivity

/-- A single positive stationary variance bound works for the centered
light form and for both unprojected weights. -/
theorem exists_cirStationaryCommonVarianceCap {ν rate ξ r D₀ R₀ L₀ : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hR : r < 1)
    (hD₀ : 0 ≤ D₀) (hR₀ : 0 ≤ R₀) (hL₀ : 0 ≤ L₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ centered, a₀ ≤ cirStationaryGardingVarianceCap ν rate ξ r D₀ R₀ L₀ centered := by
  let a₁ := cirStationaryGardingVarianceCap ν rate ξ r D₀ R₀ L₀ true
  let a₂ := cirStationaryGardingVarianceCap ν rate ξ r D₀ R₀ L₀ false
  have h₁ : 0 < a₁ := cirStationaryGardingVarianceCap_pos hν hr hξ hR hD₀ hR₀ hL₀ true
  have h₂ : 0 < a₂ := cirStationaryGardingVarianceCap_pos hν hr hξ hR hD₀ hR₀ hL₀ false
  refine ⟨min 1 (min a₁ a₂),lt_min zero_lt_one (lt_min h₁ h₂),min_le_left _ _,?_⟩
  intro centered
  apply (min_le_right (1 : ℝ) (min a₁ a₂)).trans
  cases centered
  · exact min_le_right _ _
  · exact min_le_left _ _

end DufetelleMath.MathematicalFinance
