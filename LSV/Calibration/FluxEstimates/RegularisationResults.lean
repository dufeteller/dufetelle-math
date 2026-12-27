/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.PublicCorollaries

open MeasureTheory Filter
open scoped ENNReal

namespace LSV.FluxEstimates

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- At fixed density the exact loss of calibrated mass is the integral of the
marginal times the local loss fraction. The identity requires no inverse moment. -/
theorem calibrated_regularisation_exact_defect
    (P : DensityData μ ν) (ε : ℝ) (hε : 0 < ε) :
    (∫ z, |P.f z / P.M z.1 - P.f z / (P.M z.1 + ε)| ∂μ.prod ν) =
      ∫ x, P.q x * (ε / (P.M x + ε)) ∂μ := by
  calc
    _ = ∫ z, |P.F z - P.regFlux ε z| ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [P.F_quotient, P.regFlux_quotient ε hε] with z hF hR
      rw [hF, hR]
    _ = _ := P.exact_reg_defect ε hε

/-- The fractional loss estimate also holds for an infinite inverse moment.
The right-hand side uses a nonnegative integral. -/
theorem calibrated_regularisation_extended_defect
    (P : DensityData μ ν) (ε s : ℝ)
    (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (∫ z, |P.f z / P.M z.1 - P.f z / (P.M z.1 + ε)| ∂μ.prod ν) ≤
      ENNReal.ofReal (ε ^ s) * ∫⁻ z, ENNReal.ofReal (P.inverseBudget s z) ∂μ.prod ν := by
  by_cases htop : (∫⁻ z, ENNReal.ofReal (P.inverseBudget s z) ∂μ.prod ν) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne']
    exact le_top
  · have hm : Measurable (P.inverseBudget s) :=
      (P.mv.pow_const (-s)).mul P.mp
    have h0 : 0 ≤ᵐ[μ.prod ν] P.inverseBudget s := ae_of_all _ fun z =>
      mul_nonneg (Real.rpow_nonneg (P.vpos z).le _) (P.p0 z)
    have hB := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0).mp htop
    have heq : (∫ z, |P.f z / P.M z.1 - P.f z / (P.M z.1 + ε)| ∂μ.prod ν) =
        ∫ z, |P.F z - P.regFlux ε z| ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [P.F_quotient, P.regFlux_quotient ε hε] with z hF hR
      rw [hF, hR]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hB h0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]
    exact ENNReal.ofReal_le_ofReal (P.fractional_reg_defect ε s hε hs hs1 hB)

/-- Stability when both the primitive density (or variance) and the denominator
are perturbed. The two inverse budgets are evaluated on their respective sides. -/
theorem calibrated_perturbed_regularisation_L1
    (P Q : DensityData μ ν) (ε β s : ℝ)
    (hε : 0 < ε) (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hS : Integrable (Q.inverseBudget s) (μ.prod ν))
    (hd : Integrable (fun z => P.f z - Q.f z) (μ.prod ν)) :
    (∫ z, |P.f z / P.M z.1 - Q.f z / (Q.M z.1 + ε)| ∂μ.prod ν) ≤
      ε ^ s * (∫ z, Q.inverseBudget s z ∂μ.prod ν) +
      (∫ x, |P.q x - Q.q x| ∂μ) +
      2 * (∫ z, P.inverseBudget β z ∂μ.prod ν) ^ (1 / (1 + β)) *
        (∫ z, |P.f z - Q.f z| ∂μ.prod ν) ^ (β / (1 + β)) := by
  calc
    _ = ∫ z, |P.F z - Q.regFlux ε z| ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [P.F_quotient, Q.regFlux_quotient ε hε] with z hF hR
      rw [hF, hR]
    _ ≤ _ := perturbed_regularised_flux P Q ε β s hε hβ hs hs1 hB hS hd

/-- For a common variance the weighted perturbation is controlled by one
positive moment and the unweighted density error. -/
theorem calibrated_common_variance_stability
    (P Q : DensityData μ ν) (β r : ℝ)
    (hβ : 0 < β) (hr : 1 < r) (hv : P.v = Q.v)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hA : Integrable (fun z => (P.v z) ^ r * (P.p z + Q.p z)) (μ.prod ν)) :
    (∫ z, |P.f z / P.M z.1 - Q.f z / Q.M z.1| ∂μ.prod ν) ≤
      (∫ x, |P.q x - Q.q x| ∂μ) +
      2 * (∫ z, P.inverseBudget β z ∂μ.prod ν) ^ (1 / (1 + β)) *
      (∫ z, (P.v z) ^ r * (P.p z + Q.p z) ∂μ.prod ν) ^ (β / (r * (1 + β))) *
      (∫ z, |P.p z - Q.p z| ∂μ.prod ν) ^ (β * (r - 1) / (r * (1 + β))) := by
  calc
    _ = ∫ z, |P.F z - Q.F z| ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [P.F_quotient, Q.F_quotient] with z hp hq
      rw [hp, hq]
    _ ≤ _ := same_variance_stability P Q β r hβ hr hv hB hA

end

end LSV.FluxEstimates
