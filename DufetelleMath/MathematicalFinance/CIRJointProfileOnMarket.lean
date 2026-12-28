/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCorrectionProfile

/-! Physical covariance substitutions on an arbitrary parameter space. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "U" => (Θ × ℝ)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

local notation "Pair" => (Dir × Dir)
local notation "Factor" => (cirFactorDirections T : Type)
local notation "X" => (Factor × Pair)

/-- The coefficient variables may be projected out of a larger market.
No nonzero correlation or centering of other market inputs is needed. -/
theorem exists_cirJointProfileOnMarket (e : D →L[ℝ] X) :
    ∃ u v : D → Pair, AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ v 0 ∧ u 0 = 0 ∧ v 0 = 0 ∧
      ∀ᶠ y in 𝓝 0, IsCIRJointCorrectionProfile (e y) (u y) (v y) := by
  obtain ⟨f,g,hf,hg,hf₀,hg₀,h⟩ := exists_cirJointCorrectionProfile T s
  have he := e.analyticAt 0
  have ha : AnalyticAt ℝ f (e 0) := (map_zero e).symm ▸ hf
  have hb : AnalyticAt ℝ g (e 0) := (map_zero e).symm ▸ hg
  have ht : Tendsto e (𝓝 0) (𝓝 0) := (map_zero e) ▸
    (show Tendsto e (𝓝 0) (𝓝 (e 0)) from e.continuous.continuousAt)
  exact ⟨f ∘ e,g ∘ e,ha.comp he,hb.comp he,(congrArg f (map_zero e)).trans hf₀,
    (congrArg g (map_zero e)).trans hg₀,ht.eventually h⟩

end DufetelleMath.MathematicalFinance
