/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedPhysicalSlice
import DufetelleMath.MathematicalFinance.CIRBoundedMultiplier

/-! Physical drift and covariance rates for the perturbed calibrated generator. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)
local notation "Ω₀" => (Θ × Z)

/-- Drift of the physical factor in gamma parameters. -/
noncomputable def cirPerturbedFactorDrift (ν rate ξ : ℝ) (eb : Θ → ℝ → ℝ) (t : Θ) (z : ℝ) :=
  ξ^2/2 * (ν - rate*z) + (1+z) * eb t z

/-- The factor diffusion is perturbed before taking the square. -/
noncomputable def cirPerturbedFactorVariance (ξ : ℝ) (es : Θ → ℝ → ℝ) (t : Θ) (z : ℝ) :=
  ξ^2 * z * (1 + es t z)^2

/-- The base coefficient is already scaled by b. The perturbation is
additive even at a point where the base correlation is zero. -/
noncomputable def cirPerturbedMarketCovariance (c : ℝ → ℝ → ℝ) (b : ℝ) (y : U → ℝ)
    (es : Θ → ℝ → ℝ) (ev eρ : Θ → Z → ℝ) (t : Θ) (z : Z) :=
  (c t.val z.1 + b * eρ t z) * z.2 * (1 + y (t,z.1)) * (1 + es t z.2) * Real.sqrt (1 + ev t z)

end DufetelleMath.MathematicalFinance
