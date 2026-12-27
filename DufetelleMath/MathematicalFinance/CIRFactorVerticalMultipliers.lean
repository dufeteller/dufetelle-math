/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorSquare
import DufetelleMath.MathematicalFinance.CIRVerticalJet

/-! Linear coefficients after the analytic transformation of the factor volatility. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} (hT : 0 ≤ T)

local notation "D" => cirFactorDirections T
local notation "E" => cirFactorDirectionE
local notation "B" => cirFactorDirectionB
local notation "G" => cirFactorDirectionD
local notation "r[" t "]" => projIcc 0 T hT t

/-- State multiplier including the singular part controlled by the Hardy inequality. -/
noncomputable def cirFactorStateMultiplier (ν rate : ℝ) (p : D) (t : ℝ) (z : ℝ × ℝ) :=
  ((ν-rate*z.2)*E p r[t] z.2 + G p r[t] z.2 - (1+z.2)*B p r[t] z.2)/Real.sqrt z.2

/-- Multiplier of the normalized gradient. -/
noncomputable def cirFactorGradientMultiplier (p : D) (t : ℝ) (z : ℝ × ℝ) :=
  E p r[t] z.2

theorem cirFactorStateMultiplier_linear (ν rate : ℝ) (t : ℝ) (z : ℝ × ℝ) :
    IsLinearMap ℝ fun p => cirFactorStateMultiplier hT ν rate p t z := by
  have he := cirFactorDirectionE_linear (r[t]) z.2
  have hg := cirFactorDirectionD_linear (r[t]) z.2
  have hb := cirFactorDirectionB_linear (r[t]) z.2
  constructor
  · intro p q
    dsimp only [cirFactorStateMultiplier]
    rw [he.map_add p q,hg.map_add p q,hb.map_add p q]
    ring
  · intro c p
    dsimp only [cirFactorStateMultiplier]
    rw [he.map_smul c p,hg.map_smul c p,hb.map_smul c p]
    simp only [smul_eq_mul]
    ring

theorem cirFactorGradientMultiplier_linear (t : ℝ) (z : ℝ × ℝ) :
    IsLinearMap ℝ fun p => cirFactorGradientMultiplier hT p t z :=
  cirFactorDirectionE_linear r[t] z.2

/-- Both spatial terms are linear in the transformed direction. The identity
is only needed on the open factor half-line. -/
theorem cirVerticalCurrentValue_eq_multipliers (ν rate ξ : ℝ) (p : D)
    (t : ℝ) (z : ℝ × ℝ) (hz : 0 < z.2) (u v : ℝ) :
    cirVerticalCurrentValue ν rate hT ξ (E p) (B p) t z u v =
      cirFactorStateMultiplier hT ν rate (cirFactorSquare ξ p) t z * u +
      cirFactorGradientMultiplier hT (cirFactorSquare ξ p) t z * v := by
  dsimp only [cirVerticalCurrentValue,cirFactorStateMultiplier,cirFactorGradientMultiplier]
  rw [← cirFactorEulerIncrement_eq ξ (cirFactorDirections_spec p).1 r[t] z.2 hz,
    cirFactorSquare_E,cirFactorSquare_B,cirFactorSquare_D,cirFactorDirectionD_eq]
  unfold cirFactorDiffusionIncrement cirFactorEulerIncrement
  ring

end DufetelleMath.MathematicalFinance
