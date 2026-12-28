/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianPhysicalBounds
import DufetelleMath.MathematicalFinance.CIRStationaryCommonVarianceCap

/-! A common variance cap for the compensated Gaussian physical coefficients. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- Sufficiently small physical variance gives both Gårding thresholds and a correlation cap of one half. -/
theorem exists_cirCompensatedGaussianGardingInputs {b ν ξ rate : ℝ} (hb : 1 ≤ b)
    (hν : 1 < ν) (hξ : 0 < ξ) (hr : 0 < rate) :
    ∃ a₀ D₀ R₀ Q₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 ≤ D₀ ∧ 0 ≤ R₀ ∧ 0 ≤ Q₀ ∧
      (∀ centered, a₀ ≤ cirStationaryGardingVarianceCap ν rate ξ (1/2) D₀ R₀ (b+1) centered) ∧
      ∀ {a T : ℝ} (ha : 0 < a), a ≤ a₀ → ∀ (t : Icc (0 : ℝ) T) (x j : ℝ),
        |cirGaussianCompensatedDriftPath ha.le hb t x|+|deriv (cirGaussianCompensatedDriftPath ha.le hb t) x| ≤ D₀*a ∧
        |cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate) t x| ≤ 1/2 ∧
        |cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate) t x|+
          |deriv (cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate) t) x| ≤ R₀ ∧
        |cirGaussianCompensatedOperatorPriceScorePath ha.le hb j t x| ≤ b+1 ∧
        |cirGaussianCompensatedReactionPath ha.le hb t x| ≤ Q₀ := by
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  have hθ : 0 < ν/rate := div_pos hν₀ hr
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  obtain ⟨D₀,R₀,Q₀,hD₀,hR₀,hQ₀,hBounds⟩ := exists_cirGaussianCompensatedPhysicalPath_bounds hb hν₀ hξ hθ
  obtain ⟨g,hg,hg₁,hCap⟩ := exists_cirStationaryCommonVarianceCap hν hr hξ (r := 1/2)
    (by norm_num) hD₀ hR₀ (show 0 ≤ b+1 by positivity)
  let m := ν*ξ/(Real.sqrt (ν/rate)*(1+b))
  have hm : 0 < m := by dsimp only [m]; positivity
  let a₀ := min g (m^2)
  have hg₀ : a₀ ≤ g := min_le_left _ _
  have hm₀ : a₀ ≤ m^2 := min_le_right _ _
  refine ⟨a₀,D₀,R₀,Q₀,lt_min hg (sq_pos_of_pos hm),hg₀.trans hg₁,hD₀,hR₀,hQ₀,
    (fun c => hg₀.trans (hCap c)),?_⟩
  intro a T ha ha₀ t x j
  obtain ⟨hD,hρ,hρD,hL,hQ⟩ := hBounds ha (ha₀.trans (hg₀.trans hg₁)) t x j
  have hs : Real.sqrt a ≤ m := (Real.sqrt_le_sqrt (ha₀.trans hm₀)).trans_eq (Real.sqrt_sq hm.le)
  have hρ' : |cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate) t x| ≤ 1/2 := by
    refine hρ.trans ?_
    calc
      _ ≤ m*Real.sqrt (ν/rate)*(1+b)/(2*ν*ξ) := by gcongr
      _ = _ := by
        dsimp only [m]
        field_simp [hν₀.ne', hξ.ne', (Real.sqrt_pos.2 hθ).ne', show 1+b ≠ 0 by positivity]
  have hL' : |cirGaussianCompensatedOperatorPriceScorePath ha.le hb j t x| ≤ b+1 := by
    change |-cirGaussianCompensatedTestScorePath ha.le hb j t x| ≤ b+1
    rw [abs_neg]
    exact hL
  exact ⟨hD,hρ',hρD,hL',hQ⟩

end DufetelleMath.MathematicalFinance
