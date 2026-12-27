/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FullConditionalEntropy

/-! The exact Fourier production is controlled by the original Fisher budget. -/

open MeasureTheory Set

noncomputable section

namespace LSV.TorusLSVData

/-- Both sides of the correlation bound apply to the unabsorbed production.
In particular its absolute (L^1)-in-time budget follows directly from the
original dissipation estimate. -/
theorem full_conditional_dissipation_bounds (d : TorusLSVData) (ρstar : ℝ)
    (hρ₁ : ρstar ≤ 1) (hρ : ∀ z, |d.rho z| ≤ ρstar) :
    (1-ρstar)*d.dissipation ≤ d.fullConditionalDissipation ∧
      |d.fullConditionalDissipation| ≤ (1+ρstar)*d.dissipation := by
  let Q : ℝ × ℝ → ℝ := fun z => d.p z*(d.A z^2+2*d.rho z*d.A z*d.B z+d.B z^2)
  have hc : Continuous Q := by
    let a := d.smooth_A.continuous
    let b := d.smooth_B.continuous
    exact d.sp.continuous.mul (((a.pow 2).add
      (((continuous_const.mul d.srho.continuous).mul a).mul b)).add (b.pow 2))
  have hl (z : ℝ × ℝ) : (1-ρstar)*d.energyField z ≤ Q z := by
    have hh := mul_le_mul_of_nonneg_left
      (correlation_coercivity_uniform (d.rho z) ρstar (d.A z) (d.B z) (hρ z)) (d.pp z).le
    dsimp [Q,energyField]
    linarith only [hh]
  have hu (z : ℝ × ℝ) : Q z ≤ (1+ρstar)*d.energyField z := by
    have hr : |-d.rho z| ≤ ρstar := by simpa only [abs_neg] using hρ z
    have hh := mul_le_mul_of_nonneg_left
      (correlation_coercivity_uniform (-d.rho z) ρstar (d.A z) (d.B z) hr) (d.pp z).le
    dsimp [Q,energyField]
    linarith only [hh]
  have hL := rectIntegral_mono_on d.Lx d.Ly _ _ (d.smooth_energyField.continuous.const_mul (1-ρstar))
    hc (fun z _ => hl z)
  have hU := rectIntegral_mono_on d.Lx d.Ly _ _ hc
    (d.smooth_energyField.continuous.const_mul (1+ρstar)) (fun z _ => hu z)
  simp_rw [rectIntegral,integral_const_mul] at hL hU
  change (1-ρstar)*d.dissipation ≤ d.fullConditionalDissipation at hL
  change d.fullConditionalDissipation ≤ (1+ρstar)*d.dissipation at hU
  have hn := (mul_nonneg (sub_nonneg.mpr hρ₁) d.dissipation_nonnegative).trans hL
  exact ⟨hL,(abs_of_nonneg hn).le.trans hU⟩

end LSV.TorusLSVData
