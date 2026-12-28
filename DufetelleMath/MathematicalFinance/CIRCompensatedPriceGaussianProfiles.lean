/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianRelativeRatios

/-! Bounded continuous price profiles for the compensated Gaussian jets. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

/-- The compensating ratio is smooth in price at each fixed variance. -/
theorem contDiff_cirGaussianCompensatedPriceDensity_jetRatio {b : ℝ} (hb : 1 ≤ b) (k : ℕ) (v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cirGaussianCompensatedPriceDensity_jetRatio b k v) := by
  let P := gaussianReal ((v.toNNReal : ℝ)/2) v.toNNReal
  let Q := cirGaussianCompensatedPriceDensity b v.toNNReal
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_cirConvolvedStationaryPriceDensity hb P
  have hPos (x : ℝ) : 0 < Q x := (cirConvolvedStationaryPriceDensity_normalized hb P).1 x
  have hC : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k Q) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro j _
    have hEq : iteratedDeriv j (iteratedDeriv k Q) = iteratedDeriv (j+k) Q := by
      simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
    rw [hEq]
    intro x
    exact (hasDerivAt_cirConvolvedStationaryPriceDensity_priceJet hb P (j+k) x).differentiableAt
  exact hC.div hQ (fun x => (hPos x).ne')

/-- The compensated relative price jets define bounded continuous functions. -/
noncomputable def cirGaussianCompensatedPriceDensity_ratioProfile {b : ℝ} (hb : 1 ≤ b) (k : ℕ) (v : ℝ) :
    BoundedContinuousFunction ℝ ℝ := by
  let h := cirConvolvedStationaryPriceDensity_relativeDerivBound hb k
  let C := h.choose
  let P := gaussianReal ((v.toNNReal : ℝ)/2) v.toNNReal
  let Q := cirGaussianCompensatedPriceDensity b v.toNNReal
  let R := cirGaussianCompensatedPriceDensity_jetRatio b k v
  have hR (x : ℝ) : ‖R x‖ ≤ C := by
    have hPos : 0 < Q x := (h.choose_spec.2 P).1 x
    have hJ : ‖iteratedDeriv k Q x‖ ≤ C*Q x := ((h.choose_spec.2 P).2 k le_rfl x).2
    change ‖iteratedDeriv k Q x/Q x‖ ≤ C
    rw [norm_div,Real.norm_of_nonneg hPos.le,div_le_iff₀ hPos]
    exact hJ
  exact BoundedContinuousFunction.mkOfBound ⟨R,(contDiff_cirGaussianCompensatedPriceDensity_jetRatio hb k v).continuous⟩
    (C+C) (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le (R x) (R y)).trans (add_le_add (hR x) (hR y)))

@[simp]
theorem cirGaussianCompensatedPriceDensity_ratioProfile_apply {b : ℝ} (hb : 1 ≤ b) (k : ℕ) (v x : ℝ) :
    cirGaussianCompensatedPriceDensity_ratioProfile hb k v x =
      cirGaussianCompensatedPriceDensity_jetRatio b k v x := rfl

/-- Relative price jets vary continuously in time in the global spatial supremum norm. -/
noncomputable def cirGaussianCompensatedPriceDensity_ratioPath {a b T : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (k : ℕ) : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ) := by
  let h := exists_cirGaussianCompensatedPriceDensity_jetRatio_lipschitz hb k
  let K := h.choose
  have hK := h.choose_spec
  let F := cirGaussianCompensatedPriceDensity_ratioProfile hb k
  have hF : LipschitzOnWith K F (Ici 0) := LipschitzOnWith.of_dist_le_mul fun v hv w hw => by
    have hB : 0 ≤ (K : ℝ)*dist v w := by positivity
    rw [dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le hB).mpr fun x => ?_
    change ‖F v x-F w x‖ ≤ _
    rw [← dist_eq_norm]
    exact (hK k le_rfl x).dist_le_mul v hv w hw
  exact ⟨fun t => F (a*t),hF.continuousOn.comp_continuous
    (continuous_const.mul continuous_subtype_val) (fun t => mul_nonneg ha t.property.1)⟩

end DufetelleMath.MathematicalFinance
