/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPricePhysicalOrbits

/-! Spatial translation jets of the stationary physical operator score. -/

open Set MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The signed stationary coefficient has strong bounded Bochner jets of every finite order. -/
theorem exists_cirStationaryOperatorScorePhysicalOrbits {ν rate a b : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (T : ℝ) (hT : 0 ≤ T) (j : ℝ) (heavy : Bool),
        let τ := volume.restrict (Ioc 0 T)
        let p := cirBochnerPriceCoefficientWeight hν hr j heavy hT
        let d := p (cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceDriftPath ha hb))
        let ℓ := p (cirBoundedPriceCoefficientPath j (cirStationaryOperatorPriceScorePath hb j))
        let shift := cirBochnerPriceShiftCoefficient (zero_lt_one.trans hν) hr j heavy τ
        (ContDiff ℝ n (fun v => shift v d) ∧ ∀ k ≤ n, ‖iteratedDeriv k (fun v => shift v d) 0‖ ≤ B) ∧
        (ContDiff ℝ n (fun v => shift v ℓ) ∧ ∀ k ≤ n, ‖iteratedDeriv k (fun v => shift v ℓ) 0‖ ≤ C) := by
  obtain ⟨B,C,hB,hC,hOrbit⟩ := exists_cirStationaryInitialPricePhysicalOrbits hν hr ha hb n
  refine ⟨B,C,hB,hC,?_⟩
  intro T hT j heavy τ p d ℓ shift
  let I := Icc (0 : ℝ) T
  have hD := (hOrbit T hT j heavy).1
  let F : C(I,BoundedContinuousFunction ℝ ℝ) := cirStationaryBoundedPriceTestScorePath hb j
  let L : C(I,BoundedContinuousFunction ℝ ℝ) := cirStationaryOperatorPriceScorePath hb j
  let ℓ₀ := p (cirBoundedPriceCoefficientPath j F)
  have he : ℓ = -ℓ₀ := by
    change p (cirBoundedPriceCoefficientPath j L) = -p (cirBoundedPriceCoefficientPath j F)
    have he₁ : ∀ᵐ t ∂τ, ℓ t = -ℓ₀ t := by
      filter_upwards [cirBochnerBoundedPriceCoefficientPath_ae hν hr j heavy hT L,
        cirBochnerBoundedPriceCoefficientPath_ae hν hr j heavy hT F] with t ht hu
      apply Lp.ext
      filter_upwards [ht,hu,Lp.coeFn_neg (ℓ₀ t)] with z htz huz hnz
      have hz : L (projIcc 0 T hT t) z.1 = -F (projIcc 0 T hT t) z.1 := rfl
      exact htz.trans (hz.trans ((congrArg Neg.neg huz).symm.trans hnz.symm))
    apply Lp.ext
    filter_upwards [he₁,Lp.coeFn_neg ℓ₀] with t h₁ h₂
    exact h₁.trans h₂.symm
  have hValue : (fun v => shift v ℓ) = -(fun v => shift v ℓ₀) := by
    funext v
    exact (congrArg (shift v) he).trans (map_neg (shift v) ℓ₀)
  have hL := (hOrbit T hT j heavy).2
  refine ⟨hD, hValue.symm ▸ hL.1.neg,fun k hk => ?_⟩
  have hn := congrArg (fun f => iteratedDeriv k f (0 : ℝ)) hValue
  rw [iteratedDeriv_neg] at hn
  exact ((congrArg norm hn).trans (norm_neg _)).le.trans (hL.2 k hk)

end DufetelleMath.MathematicalFinance
