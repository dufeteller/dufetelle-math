/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.PrimitiveFlux
import LSV.Calibration.FluxEstimates.MixedRegularisationBound

/-!
# Mixed-flux regularisation at a fixed density

The attenuation lemma applies to the actual quotient of the primitive density
data. The conditional inverse budget follows from the factor moment.
-/

open MeasureTheory Filter

namespace LSV.FluxEstimates

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Fixed-density mixed flux: the regularisation has order `ε^s` under the
same inverse moment of order `s` as the price flux. No probability-mass
normalisation is needed. -/
theorem calibrated_mixed_regularisation_L1
    (P : DensityData μ ν) (ε s : ℝ)
    (hε : 0 ≤ ε) (hs : 0 < s) (hs1 : s ≤ 1)
    (hB : Integrable (P.inverseBudget s) (μ.prod ν)) :
    (∫ z, |Real.sqrt ((P.f z / P.M z.1) * P.p z) -
      Real.sqrt ((P.f z / (P.M z.1 + ε)) * P.p z)| ∂μ.prod ν)
      ≤ (ε / 2) ^ s * ∫ z, P.inverseBudget s z ∂μ.prod ν := by
  have hbudget := P.inverse_budget s hs hB
  have hbound := mixed_flux_attenuation_L1 P.F P.p P.q P.M ε s P.flux_data.1
    P.ip P.F_nonneg P.p0 P.M_measurable P.M_pos P.flux_data.2.1
    (ae_of_all _ fun _ => rfl) hε hs hs1 hbudget.1
  have hperturbed : ∀ᵐ z ∂μ.prod ν,
      P.F z * (P.M z.1 / (P.M z.1 + ε)) = P.f z / (P.M z.1 + ε) := by
    filter_upwards [P.F_quotient] with z hz
    have hm := P.M_pos z.1
    have hd : 0 < P.M z.1 + ε := add_pos_of_pos_of_nonneg hm hε
    rw [hz]
    field_simp [hm.ne', hd.ne']
  have heq :
      (∫ z, |Real.sqrt (P.F z * P.p z) -
        Real.sqrt ((P.F z * (P.M z.1 / (P.M z.1 + ε))) * P.p z)| ∂μ.prod ν) =
      ∫ z, |Real.sqrt ((P.f z / P.M z.1) * P.p z) -
        Real.sqrt ((P.f z / (P.M z.1 + ε)) * P.p z)| ∂μ.prod ν := by
    apply integral_congr_ae
    filter_upwards [P.F_quotient, hperturbed] with z hz he
    rw [he, hz]
  rw [← heq]
  exact hbound.trans (mul_le_mul_of_nonneg_left hbudget.2 (Real.rpow_nonneg
    (div_nonneg hε (by norm_num)) _))

end

end LSV.FluxEstimates
