/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalFieldAction
import DufetelleMath.MathematicalFinance.CIRAnalyticLocalCurrent

/-! Analytic vertical action on any measurable selection of dates. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate T₀ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "W" => (B × B × B)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "P" => (cirFactorDirections T₀ : Type)
local notation "E" => cirFactorDirectionE
local notation "D" => cirFactorDirectionD
local notation "R" => cirFactorDirectionB

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- The factor variation is read at the selected time. The bound at the
market is independent of the schedule and of the length of the step. -/
theorem exists_cirAnalyticVerticalAction {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : ℝ → Θ) (hθ : Measurable θ) (ξ : ℝ) (g : X → P) {p : X}
    (hg : AnalyticAt ℝ g p) :
    ∃ z : ℝ → X → W, (∀ t x, ∀ᵐ r ∂μ,
      (z t x).1 r = 2*E (cirFactorSquare ξ (g x)) (θ t) r.2 ∧
      (z t x).2.1 r = D (cirFactorSquare ξ (g x)) (θ t) r.2 ∧
      (z t x).2.2 r = R (cirFactorSquare ξ (g x)) (θ t) r.2) ∧
      HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := T) j
        (fun t x => cirPerturbedVerticalEnergyForm hν hr j false (z t x) 0) p
        (cirPerturbedVerticalFluxConstant ν rate*2*‖cirFactorSquare ξ (g p)‖) := by
  obtain ⟨z,he,hz⟩ := exists_cirVerticalFieldAction (T := T) hν hr j θ hθ
  let f := cirFactorSquare ξ ∘ g
  have hf : AnalyticAt ℝ f p := (cirFactorSquare_analyticAt ξ (g p)).comp hg
  refine ⟨fun t x => z t (f x),fun t x => he t (f x),?_⟩
  exact HasCIRLinearCurrentAction.analytic j hz hf
    (fun t v => cirPerturbedVerticalEnergyForm_negativePart hν hr j false (z t (f p)) 0 v)

end DufetelleMath.MathematicalFinance
