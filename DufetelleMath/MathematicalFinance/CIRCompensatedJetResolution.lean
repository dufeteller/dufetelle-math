/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianBandEquivalences
import DufetelleMath.MathematicalFinance.CIRPhysicalJetResolutionOfEquivs

/-! Common estimates and compatible physical resolutions for the compensated system. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate ξ T₀ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)

/-- The order-independent cutoff supplies a simultaneous resolution on every price band
and every initial interval with a single pair of diagonal graph bounds. -/
theorem exists_cirCompensatedJetResolution (T₀ : ℝ)
    (ha₀ : a ≤ cirCompensatedGaussianHigherPhysicalInverseCap hb hν hr hξ) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ {T : ℝ} (j : ℝ) (hT : 0 ≤ T) (_ : T ≤ T₀)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)],
      Nonempty (CIRPhysicalJetResolution hν hr (cirCompensatedJetEquation hν hr ξ ha hb j hT) B₀ B₁) := by
  have H := exists_cirCompensatedGaussianBandEquivalences ha hb hν hr hξ T₀ ha₀
  refine H.elim fun B₀ H₀ => H₀.elim fun B₁ H₁ =>
    ⟨B₀,B₁,H₁.1,H₁.2.1,?_⟩
  intro T j hT hTop hLight hHeavy
  have e := @H₁.2.2 T j hT hTop hLight hHeavy
  refine e.elim fun e₀ h => h.elim fun e₁ he => ⟨?_⟩
  let L := cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j
  let light := fun p => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
  let heavy := fun p => cirBochnerPriceCoefficientWeight hν hr j true hT (cirBoundedPriceCoefficientPath j p)
  let A := ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
  let D := cirGaussianCompensatedDriftPath (T := T) ha.le hb
  let C := cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
    (cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate))
  let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
  exact cirPhysicalJetResolutionOfEquivs hν hr (cirCompensatedJetEquation hν hr ξ ha hb j hT)
    (light L) (heavy A) (heavy D) (heavy C) (heavy L) σ rfl rfl e₀ e₁ he.1 he.2.1
    he.2.2.1 he.2.2.2.1 he.2.2.2.2

end DufetelleMath.MathematicalFinance
