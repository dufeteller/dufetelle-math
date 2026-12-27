/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.StabilityAssembly

open MeasureTheory Filter

namespace LSV.FluxEstimates

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Quantitative stability for the actual calibrated quotients. The two
numerators only need a globally integrable difference. -/
theorem calibrated_flux_quotient_stability
    (P Q : DensityData μ ν) (β : ℝ) (hβ : 0 < β)
    (hB : Integrable (P.inverseBudget β) (μ.prod ν))
    (hD : Integrable (fun z => P.f z - Q.f z) (μ.prod ν)) :
    (∫ z, |P.f z / P.M z.1 - Q.f z / Q.M z.1| ∂μ.prod ν) ≤
      (∫ x, |P.q x - Q.q x| ∂μ) +
        2 * (∫ z, P.inverseBudget β z ∂μ.prod ν) ^ (1 / (1 + β)) *
          (∫ z, |P.f z - Q.f z| ∂μ.prod ν) ^ (β / (1 + β)) := by
  have heq : (∫ z, |P.F z - Q.F z| ∂μ.prod ν) =
      ∫ z, |P.f z / P.M z.1 - Q.f z / Q.M z.1| ∂μ.prod ν := by
    apply integral_congr_ae
    filter_upwards [P.F_quotient, Q.F_quotient] with z hp hq
    rw [hp, hq]
  rw [← heq]
  exact quantitative_flux_stability P Q β hβ hB hD

end

end LSV.FluxEstimates
