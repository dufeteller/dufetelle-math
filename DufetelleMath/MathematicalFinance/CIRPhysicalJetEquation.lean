/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes

/-! Local two-weight equations, diagonal bounds and solution operators. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate j T : ℝ} [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "F[" w "]" => cirPhysicalJetSource ν rate j T w
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w

/-- Two physical equations on one price band. The second load may depend on the light state. -/
structure PairedGraphEquation (F₀ F₁ G₀ G₁ Y₀ Y₁ : Type)
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] where
  light : G₀ →L[ℝ] Y₀
  heavy : G₁ →L[ℝ] Y₁
  raw : F₀ → Y₀
  ranked : F₁ → G₀ → Y₁

/-- A simultaneous solution on the light and heavy graphs, with bounds for the two diagonals. -/
structure PairedGraphResolution {F₀ F₁ G₀ G₁ Y₀ Y₁ : Type}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    (P : PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁) (B₀ B₁ : ℝ)
    (restrict : F₁ → F₀) (matchesAt : G₀ → G₁ → Prop) where
  solve : F₁ →L[ℝ] G₀ × G₁
  invLight : P.light.IsInvertible
  invHeavy : P.heavy.IsInvertible
  boundLight : ∀ u, ‖u‖ ≤ B₀ * ‖P.light u‖
  boundHeavy : ∀ u, ‖u‖ ≤ B₁ * ‖P.heavy u‖
  light : ∀ f g, restrict g = f → P.light (solve g).1 = P.raw f
  heavy : ∀ g, P.heavy (solve g).2 = P.ranked g (solve g).1
  agree : ∀ g, matchesAt (solve g).1 (solve g).2

/-- A two-weight system on zero-trace CIR time graphs. -/
abbrev CIRPhysicalJetEquation (ν rate j T : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] :=
  PairedGraphEquation (cirPhysicalJetSource ν rate j T false) (cirPhysicalJetSource ν rate j T true)
    (cirPhysicalJetTimeGraph ν rate j T false) (cirPhysicalJetTimeGraph ν rate j T true)
    (cirPhysicalJetDual ν rate j T false) (cirPhysicalJetDual ν rate j T true)

/-- The weighted solution uses the canonical heavy-to-light restriction on sources and states. -/
abbrev CIRPhysicalJetResolution (hν : 1 < ν) (hr : 0 < rate)
    (P : CIRPhysicalJetEquation ν rate j T) (B₀ B₁ : ℝ) :=
  PairedGraphResolution P B₀ B₁ (cirBochnerFluxData_restrictHeavy hν hr j)
    (cirPhysicalJetMatches hν hr j)

/-- Transport a graph estimate along a certified equality of forward operators. -/
theorem cirPhysicalJet_bound_of_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] F} (e : E ≃L[ℝ] F) {B : ℝ}
    (h : e.toContinuousLinearMap = A) (he : ‖e.symm.toContinuousLinearMap‖ ≤ B) :
    ∀ x, ‖x‖ ≤ B * ‖A x‖ := by
  subst A
  exact cirContinuousEquiv_graphEstimate e he

/-- Uniqueness in either diagonal problem. -/
theorem cirPhysicalJet_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] F} (h : A.IsInvertible) : Function.Injective A := by
  obtain ⟨e,he⟩ := h
  subst A
  exact e.injective

variable (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b)

/-- The compensated physical reference with its full light and ranked heavy equations. -/
noncomputable def cirCompensatedJetEquation (j : ℝ) (hT : 0 ≤ T)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] : CIRPhysicalJetEquation ν rate j T :=
  ⟨cirCompensatedLightDiagonal ha hb hν hr ξ j hT,
    cirCompensatedHeavyDiagonal ha hb hν hr ξ j hT,
    cirCompensatedLightLoad ha hb hν hr j hT,
    cirCompensatedHeavyLoad ha hb hν hr ξ j hT⟩

end DufetelleMath.MathematicalFinance
