/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedInequality
import LSV.Calibration.CIR.FactorBudget

/-!
# Common constants for regularizations with the same ellipticity and price Lipschitz bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
namespace Market
variable (D : Market) (P : Parameters) {a : Field} {A : V5.Elliptic a D.T}


def withTarget {a : Field} (A : V5.Elliptic a D.T) : Market := {D with a, H := A}

theorem withTarget_spatial {K : ℝ≥0} (hr : D.Spatial K) : (D.withTarget A).Spatial K := hr

theorem same_coercivity (ha : D.H.SameBounds A) :
    (D.withTarget A).coercivity P = D.coercivity P := by
  simp only [coercivity,withTarget,ha.1]

theorem same_mixed (ha : D.H.SameBounds A) (K : ℝ≥0) (δ : ℝ) :
    (D.withTarget A).mixedFactor P K δ = D.mixedFactor P K δ := by
  simp only [mixedFactor,slopeCost,mixedLip,withTarget,ha.1,ha.2.1,ha.2.2]

theorem same_plain (ha : D.H.SameBounds A) (K : ℝ≥0) (m : ℕ) (C α δ : ℝ) :
    (D.withTarget A).plainConstant P K m C α δ = D.plainConstant P K m C α δ := by
  unfold plainConstant
  rw [D.same_mixed P ha]
  rfl

theorem regularized_score (m : ℕ) (hm : 2 ≤ m) :
    ∃ B : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ}, V5.PriceEquation a D.T Q →
        ∀ q : LSV.Interval.PriceDensity D.T Q,
        (∫ s in Ioc (0:ℝ) D.T, s^m*Score.square Q q.score s) ≤ B := by
  obtain ⟨K,hK,h⟩ := D.H.uniform_scores D.pos (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨LogApprox.fee D.T m 2 K*D.T,?_⟩
  intro a A ha Q hQ q
  have hh : (2:ℝ)/2 ≤ (m:ℝ) := by
    have hu : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hb := (LogApprox.dyadic_fee (h A ha hQ q).1 D.pos hK.le (by positivity) hh).upper
  simpa only [V5.scorePower,Real.rpow_two,sq_abs,Real.rpow_natCast,Score.square] using hb

end Market
end
end LSV.Calibration.CIR
