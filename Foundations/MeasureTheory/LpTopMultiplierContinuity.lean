/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.BoundedRealLpMultiplier

/-! Operator-norm continuity of multiplication by a bounded coefficient. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace DufetelleMath.MeasureTheory

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The norm of an essential supremum class is an almost-everywhere bound
on the norm of its representative. -/
theorem ae_norm_le_Lp_top (b : Lp ℝ ⊤ μ) : ∀ᵐ z ∂μ, ‖b z‖ ≤ ‖b‖ := by
  have h : ∀ᵐ z ∂μ, ‖b z‖ₑ ≤ ‖b‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable b)]
    exact ae_le_eLpNormEssSup
  exact h.mono fun z hz => by
    rw [← toReal_enorm, ← toReal_enorm]
    exact ENNReal.toReal_mono (by simp) hz

/-- Bounded real coefficients act linearly and continuously on the space
of bounded operators on `Lp`. -/
noncomputable def lpTopMultiplier (μ : Measure Z) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ ⊤ μ →L[ℝ] Lp ℝ p μ →L[ℝ] Lp ℝ p μ := by
  let M (b : Lp ℝ ⊤ μ) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
    boundedRealLpMultiplier (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b)
  have hM (b : Lp ℝ ⊤ μ) (u : Lp ℝ p μ) : M b u =ᵐ[μ] fun z => b z*u z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b) u
  let L : Lp ℝ ⊤ μ →ₗ[ℝ] Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
    { toFun := M
      map_add' b c := by
        ext u : 1
        apply Lp.ext
        filter_upwards [hM (b+c) u, hM b u, hM c u, Lp.coeFn_add b c,
          Lp.coeFn_add (M b u) (M c u)] with z hbc hb hc h₀ h₁
        change M (b+c) u z = (M b u+M c u) z
        rw [hbc,h₀,h₁,Pi.add_apply,Pi.add_apply,hb,hc,add_mul]
      map_smul' a b := by
        ext u : 1
        apply Lp.ext
        filter_upwards [hM (a • b) u, hM b u, Lp.coeFn_smul a b,
          Lp.coeFn_smul a (M b u)] with z hab hb h₀ h₁
        change M (a • b) u z = (a • M b u) z
        rw [hab,h₀,h₁,Pi.smul_apply,Pi.smul_apply,hb,smul_mul_assoc] }
  refine L.mkContinuous 1 fun b => ?_
  change ‖M b‖ ≤ 1*‖b‖
  rw [one_mul]
  exact norm_boundedRealLpMultiplier_le (p := p) (Lp.aestronglyMeasurable b) (norm_nonneg _) (ae_norm_le_Lp_top b)

theorem lpTopMultiplier_apply (b : Lp ℝ ⊤ μ) :
    lpTopMultiplier μ p b = boundedRealLpMultiplier (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b) := rfl

/-- The norm of a multiplication operator is controlled by the essential
supremum norm of its coefficient. -/
theorem lpTopMultiplier_apply_norm_le (b : Lp ℝ ⊤ μ) : ‖lpTopMultiplier μ p b‖ ≤ ‖b‖ :=
  norm_boundedRealLpMultiplier_le (p := p) (Lp.aestronglyMeasurable b) (norm_nonneg _) (ae_norm_le_Lp_top b)

end DufetelleMath.MeasureTheory
