/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianCurrent

/-! The compensated CIR product law satisfies the interior flux identity. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The compensated heat profile supplies the physical price current for the stationary gamma product. -/
theorem cirCompensatedGaussianProduct_fluxBalance {a b ν rate t x y : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hν : 0 < ν) (hr : 0 < rate) (ht : 0 < t) (hy : 0 < y) :
    let q := cirGaussianCompensatedPriceDensityAt a b
    let J := cirGaussianCompensatedPriceCurrent a b t
    let π := gammaPDFReal ν rate
    deriv (fun s => q s x*π y) t =
      deriv (fun u => J u*((y/(ν/rate))*π y)) x +
        deriv (fun u => deriv (fun z => J u*(z/ν*π z)) y) x := by
  intro q J π
  obtain ⟨hSpace,hTime⟩ := hasDerivAt_cirGaussianCompensatedPriceDensityAt_current ha hb ht x
  have hVertical : HasDerivAt (fun z => z/ν*π z) ((1-y/(ν/rate))*π y) y := by
    have h := (hasDerivAt_mul_cirGammaPDF hν hr hy).div_const ν
    convert h using 1
    · funext z
      change z/ν*π z = z*π z/ν
      ring
    · change (1-y/(ν/rate))*π y = (ν*(1-y/(ν/rate))*π y)/ν
      field_simp [hν.ne']
  exact compensatedProductReference_fluxBalance (q := q) (priceCurrent := J) (π := π)
    (m := fun z => z/(ν/rate)) (H := fun z => z/ν) hSpace hTime hVertical

end DufetelleMath.MathematicalFinance
