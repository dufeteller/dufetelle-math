/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedPriceDerivativePaths
import DufetelleMath.MathematicalFinance.CIRStationaryPricePathJetOrbits

/-! Lift a uniformly spatially smooth coefficient path into strong price-shift orbits. -/

open Set MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- A common bounded spatial derivative budget gives strong Bochner price jets across all bands. -/
theorem cirBochnerBoundedPriceCoefficientPath_uniformPriceJet {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j : ℝ) (heavy : Bool)
    (f : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ)) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hSmooth : ∀ t, ContDiff ℝ (n+2 : ℕ) (f t : ℝ → ℝ))
    (hBound : ∀ k ≤ n+2, ∀ t x, ‖iteratedDeriv k (f t : ℝ → ℝ) x‖ ≤ M) :
    let τ := volume.restrict (Ioc 0 T)
    let u := cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j f)
    let o := fun x : ℝ => cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j heavy τ x u
    ContDiff ℝ n o ∧ ∀ k ≤ n, ‖iteratedDeriv k o 0‖ ≤ M := by
  intro τ u o
  obtain ⟨b,hb,hValue,hBud,hDeriv,hLip⟩ := exists_boundedContinuousPriceDerivativePaths f n hM hSmooth hBound
  have hN (k : ℕ) (hk : k ≤ n) : ‖b k‖ ≤ M :=
    (ContinuousMap.norm_le _ hM).mpr (hBud k (hk.trans (Nat.le_succ n)))
  have he := cirBochnerBoundedPriceCoefficientPath_priceJet hν hr j heavy hT b n hN
    (fun _ => M) (fun _ => hM)
    (fun k hk t x => (hDeriv k hk t x).differentiableAt)
    (fun k hk t x => (hDeriv k hk t x).deriv.symm) hLip
  let L (g : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ)) :=
    cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j g)
  let shift (z : Lp (Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) ⊤ τ) :=
    fun x => cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j heavy τ x z
  have hO : shift (L (b 0)) = o := congrArg (fun g => shift (L g)) hb
  exact ⟨hO ▸ he.1,fun k hk =>
    (congrArg (fun φ => ‖iteratedDeriv k φ 0‖) hO).ge.trans ((he.2 k hk).2)⟩

end DufetelleMath.MathematicalFinance
