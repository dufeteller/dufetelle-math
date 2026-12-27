/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedPriceBandTrace
import Foundations.Analysis.TimeEnergyOperator

/-! Lift a pair of physical pivot traces to a continuous unit-band trace. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A pair of continuous weak traces with a common spatial scale gives a
continuous band trace with that same time bound. -/
theorem exists_physicalWeakBandTrace {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x) (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x)
    (K u v : ℝ) (hK : 0 ≤ K) (obs obs' : ℝ → Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)))
    (hPair : ∃ c c' : C(Icc (0 : ℝ) T,Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w))),
      c ⟨0,le_rfl,hT⟩ = 0 ∧ c' ⟨0,le_rfl,hT⟩ = 0 ∧
      (fun t => c (clampTimeInterval hT t)) =ᵐ[volume.restrict (Ioc 0 T)] obs ∧
      (fun t => c' (clampTimeInterval hT t)) =ᵐ[volume.restrict (Ioc 0 T)] obs' ∧
      ‖c‖ ≤ K*u ∧ ‖c'‖ ≤ K*v ∧
      ∀ (t : Icc (0 : ℝ) T) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, c' t x*φ x) = -(∫ x, c t x*deriv φ x)) :
    ∃ B : C(Icc (0 : ℝ) T,C(Icc a (a+1),ℝ)), B ⟨0,le_rfl,hT⟩ = 0 ∧
      ‖B‖ ≤ (2*(Real.sqrt b)⁻¹*K)*max u v ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc a (a+1),
        B (clampTimeInterval hT t) ⟨x,hx⟩ = obs t x := by
  obtain ⟨c,c',h₀,h₁,hc,_,hcu,hcv,hWeak⟩ := hPair
  obtain ⟨B,hBn,hB₀,he⟩ := exists_weightedPriceSobolevBandTrace hw hp a b hb hB c c' hWeak
  refine ⟨B,hB₀ _ h₀ h₁,?_,?_⟩
  · have hNorm : max ‖c‖ ‖c'‖ ≤ K*max u v :=
      max_le (hcu.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK))
        (hcv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK))
    exact hBn.trans ((mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  · filter_upwards [hc] with t ht
    exact (he (clampTimeInterval hT t)).mono (fun x hx hm =>
      (hx hm).trans (congrArg (fun z : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)) => z x) ht))

end DufetelleMath.Analysis
