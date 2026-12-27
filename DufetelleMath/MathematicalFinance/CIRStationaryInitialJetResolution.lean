/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialBandEquivalences
import DufetelleMath.MathematicalFinance.CIRPhysicalJetResolutionOfEquivs

/-! Uniform stationary two-weight resolution from the physical diagonal equivalences. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate ξ r R₀ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hR₀ : 0 ≤ R₀)

/-- Uniform linear solutions to both stationary equations on every band and initial interval. -/
theorem exists_cirStationaryInitialJetResolution (T₀ : ℝ)
    (ha₀ : a ≤ cirStationaryInitialHigherPhysicalInverseCap hb hν hr hξ hr₀ hr₁ hR₀) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ {T : ℝ} (j : ℝ) (hT : 0 ≤ T) (_ : T ≤ T₀)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
      (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
      (_ : ∀ t, ContDiff ℝ 1 (ρ t)) (_ : ∀ t x, |ρ t x| ≤ r)
      (_ : ∀ t x, |ρ t x| + |deriv (ρ t) x| ≤ R₀),
      Nonempty (CIRPhysicalJetResolution hν hr (cirStationaryInitialJetEquation ha hb hν hr ξ j hT ρ) B₀ B₁) := by
  have H := exists_cirStationaryInitialBandEquivalences ha hb hν hr hξ hr₀ hr₁ hR₀ T₀ ha₀
  refine H.elim fun U hU => hU.elim fun B₀ H₀ => H₀.elim fun B₁ H₁ =>
    ⟨B₀,B₁,H₁.2.1,H₁.2.2.1,?_⟩
  intro T j hT hTop hLight hHeavy ρ hρ hρb hρd
  have e := @H₁.2.2.2 T j hT hTop hLight hHeavy ρ hρ hρb hρd
  refine e.elim fun e₀ h => h.elim fun e₁ he => ⟨?_⟩
  let L := cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j
  let light := fun p => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
  let heavy := fun p => cirBochnerPriceCoefficientWeight hν hr j true hT (cirBoundedPriceCoefficientPath j p)
  let A := ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
  let D := cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb)
  let C := cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ
  let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
  exact cirPhysicalJetResolutionOfEquivs hν hr (cirStationaryInitialJetEquation ha hb hν hr ξ j hT ρ)
    (light L) (heavy A) (heavy D) (heavy C) (heavy L) σ rfl rfl e₀ e₁ he.1 he.2.1
    he.2.2.1 he.2.2.2.1 he.2.2.2.2.2

end DufetelleMath.MathematicalFinance
