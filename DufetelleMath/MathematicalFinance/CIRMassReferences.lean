/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMassPaths
import DufetelleMath.MathematicalFinance.CIRCompensatedLightEquation
import DufetelleMath.MathematicalFinance.CIRPointwiseLightEquation

/-! The two order-zero light equations conserve the physical reference mass. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T a b r : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
  (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (hT : 0 < T) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] (hj : j = 0)

include hj in
/-- At the compensated reference the time derivative of the test
cancels the nonzero reaction in the light equation. -/
theorem cirCompensatedJetEquation_massBalance :
    HasCIRMassBalance hT j (cirGaussianCompensatedPriceDensityAt a b)
      (cirCompensatedJetEquation hν hr ξ ha hb j hT.le) := by
  subst j
  have hbnd := exists_cirGaussianMassPriceProfile_bound ha hb T
  refine hasCIRMassBalance_of_paths hν hr hT ξ _ (cirGaussianMassPriceProfile a b)
    (cirGaussianCompensatedOperatorPriceScorePath ha.le hb 0)
    (cirGaussianCompensatedReactionPath ha.le hb) _ (M := hbnd.choose)
    (fun _ _ _ => rfl) (fun t _ => contDiff_cirGaussianMassPriceProfile hb a t)
    (fun t ht => hbnd.choose_spec.2 ⟨t,ht⟩)
    (fun x => (continuous_cirGaussianMassPriceProfile hb a x).continuousOn)
    (deriv_cirGaussianMassPriceProfile ha hb)
    (hasDerivAt_cirGaussianMassPriceProfile_time ha hb) ?_
  intro g y he
  have hh := cirCompensatedJetEquation_light_ae hν hr ξ 0 ha hb hT.le g y he
  exact hh.mono fun _ h => ⟨_,_,_,h⟩

include hj in
/-- For pointwise time-continuous correlations the stationary reference
has zero reaction and the time-independent mass test works for every flux. -/
theorem cirPointwiseStationaryJetEquation_massBalance
    (ρ : Icc (0 : ℝ) T → ℝ → ℝ) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (s : ℕ) (hs : 4 ≤ s)
    {M : ℝ} (hM : 0 ≤ M) (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    HasCIRMassBalance hT j (fun _ => cirStationaryPriceDensity b)
      (cirPointwiseStationaryJetEquation ha hb hν hr ξ j hT.le ρ) := by
  subst j
  have hbnd := exists_cirStationaryMassPriceProfile_bound hb
  refine hasCIRMassBalance_of_paths hν hr hT ξ _ (fun _ => cirStationaryMassPriceProfile b)
    (cirStationaryOperatorPriceScorePath (zero_le_one.trans hb) 0) 0 _ (M := hbnd.choose)
    (fun _ _ _ => rfl) (fun _ _ => contDiff_cirStationaryMassPriceProfile b)
    (fun _ _ => hbnd.choose_spec.2) (fun _ => continuousOn_const)
    (deriv_cirStationaryMassPriceProfile hb)
    (fun t _ => hasDerivAt_cirStationaryMassPriceProfile_time b t.val) ?_
  intro g y he
  have hh := cirPointwiseStationaryJetEquation_light_ae ha hb hν hr ξ 0 hT.le ρ hρb ht s hs hM hρ hρB y g he
  exact hh.mono fun _ h => ⟨_,_,_,h⟩

end DufetelleMath.MathematicalFinance
