/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationarySmoothStaticCoefficientOrbit
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceHigherCoefficientBudget

/-! Uniform physical translation jets of the actual stationary drift and test score. -/

open Set MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

/-- The order bounds of the stationary drift and test correction give
smooth physical Bochner orbits with the same bound at every price center,
horizon and weight. -/
theorem exists_cirStationaryInitialPricePhysicalOrbits {ν rate a b : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (T : ℝ) (hT : 0 ≤ T) (j : ℝ) (heavy : Bool),
        let τ := volume.restrict (Ioc 0 T)
        let p := cirBochnerPriceCoefficientWeight hν hr j heavy hT
        let d := p (cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceDriftPath ha hb))
        let ℓ := p (cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceTestScorePath hb j))
        let shift := cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy τ
        (ContDiff ℝ n (fun v => shift v d) ∧ ∀ k ≤ n, ‖iteratedDeriv k (fun v => shift v d) 0‖ ≤ B) ∧
        (ContDiff ℝ n (fun v => shift v ℓ) ∧ ∀ k ≤ n, ‖iteratedDeriv k (fun v => shift v ℓ) 0‖ ≤ C) := by
  obtain ⟨B,C,hB,hC,hD,hL⟩ := exists_norm_cirStationaryInitialPriceCoefficientDerivatives (a := a) hb (n+2)
  refine ⟨B,C,hB,hC,?_⟩
  intro T hT j heavy τ p d ℓ shift
  let I := Icc (0 : ℝ) T
  have hd (x : ℝ) : ‖cirStationaryPriceDrift a b x‖ ≤ B := by
    simpa only [iteratedDeriv_zero] using hD 0 (Nat.zero_le (n+2)) x
  have hm (x : ℝ) : ‖cirStationaryPriceTestScore b j x‖ ≤ C := by
    simpa only [iteratedDeriv_zero] using hL 0 (Nat.zero_le (n+2)) j x
  have hLs : ContDiff ℝ ⊤ (cirStationaryPriceTestScore b j) :=
    (contDiff_const.mul (contDiff_cirPriceBandScore 0)).sub (contDiff_cirPriceBandScore j)
  have heD : cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceDriftPath (T := T) ha hb) =
      ContinuousMap.const I (cirStaticPriceCoefficient j (cirStationaryPriceDrift a b)
        (contDiff_cirStationaryPriceDrift a b).continuous hd) := by
    apply ContinuousMap.ext
    intro t
    unfold cirStaticPriceCoefficient
    change cirBoundedPriceCoefficient j (cirStationaryBoundedPriceDriftPath ha hb t) = cirBoundedPriceCoefficient j _
    apply congrArg (cirBoundedPriceCoefficient j)
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  have heL : cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceTestScorePath (T := T) hb j) =
      ContinuousMap.const I (cirStaticPriceCoefficient j (cirStationaryPriceTestScore b j) hLs.continuous hm) := by
    apply ContinuousMap.ext
    intro t
    unfold cirStaticPriceCoefficient
    change cirBoundedPriceCoefficient j (cirStationaryBoundedPriceTestScorePath hb j t) = cirBoundedPriceCoefficient j _
    apply congrArg (cirBoundedPriceCoefficient j)
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  have h₀ := cirStaticPriceCoefficientBochner_priceJet hν hr j heavy hT (cirStationaryPriceDrift a b)
    (contDiff_cirStationaryPriceDrift a b) n hB hD
  have h₁ := cirStaticPriceCoefficientBochner_priceJet hν hr j heavy hT (cirStationaryPriceTestScore b j)
    hLs n hC (fun k hk x => hL k hk j x)
  exact ⟨by simpa only [d,p,shift,heD] using h₀,by simpa only [ℓ,p,shift,heL] using h₁⟩

end DufetelleMath.MathematicalFinance
