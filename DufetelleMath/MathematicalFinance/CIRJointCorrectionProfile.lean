/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCovarianceProfile

/-! Simultaneous substitutions for the two terms in the perturbed normalized flux. -/

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "G" => (cirFactorDirections T : Type)
local notation "X" => (G × D × D)
local notation "V" => cirJointVarianceValue

/-- The first substitution multiplies the price and the reference covariance
terms. The second acts only on the covariance term with unit correlation. -/
def IsCIRJointCorrectionProfile (p : X) (f g : D × D) : Prop :=
  f.1 = p.2.1 ∧ g.1 = 0 ∧ ∀ (t : Θ) (z : State) (ρ : ℝ),
    ρ * V f.2 t z + V g.2 t z =
      (ρ + V p.2.2 t z) * (1 + cirFactorDirectionE p.1 t z.2) *
        Real.sqrt (1 + V p.2.1 t z) - ρ

variable (T s)

/-- Both substitutions are analytic near zero, with the same coefficient
neighborhood for all times, prices, factor levels and correlations. -/
theorem exists_cirJointCorrectionProfile :
    ∃ f g : X → D × D, AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ f 0 = 0 ∧ g 0 = 0 ∧
      ∀ᶠ e in 𝓝 (0 : X), IsCIRJointCorrectionProfile e (f e) (g e) := by
  obtain ⟨d,b,hd,hb,hd₀,hb₀,h⟩ := exists_cirJointCovarianceProfile T s
  let v := (ContinuousLinearMap.fst ℝ D D).comp (ContinuousLinearMap.snd ℝ G (D × D))
  exact ⟨fun p => (v p,d p), fun p => (0,b p), (v.analyticAt 0).prod hd,
    analyticAt_const.prod hb, Prod.ext rfl hd₀, Prod.ext rfl hb₀,
    h.mono fun _ he => ⟨rfl,rfl,he⟩⟩

end DufetelleMath.MathematicalFinance
