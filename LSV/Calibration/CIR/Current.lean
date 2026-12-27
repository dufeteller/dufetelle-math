/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MeanLimit

/-!
# Identification of all limiting fluxes in physical variables
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)


open V5 (dx dy boundedTest priceTest factorTest)

theorem effective_fluxes :
    ((D.data P).priceFlux L.p =ᵐ[(D.model P).cylinder] fun z =>
      Physical.variance D L.p z * L.p z) ∧
    ((D.data P).mixedFlux L.p =ᵐ[(D.model P).cylinder] fun z =>
      D.ρ z.1 * (P.σ*√z.2) * √(Physical.variance D L.p z) * L.p z) := by
  have he : (D.data P).priceFlux L.p =ᵐ[(D.model P).cylinder] fun z =>
      Physical.variance D L.p z * L.p z := by
    filter_upwards [L.identify.2] with z hz
    rw [V5.Data.priceFlux,Physical.calibrated_eq,← hz,Physical.variance]
    change D.a z.1 * (z.2 * L.p z / Physical.mean L.p z.1) = _
    ring
  refine ⟨he,?_⟩
  filter_upwards [(D.model P).ae_domain,he] with z hz h
  exact (D.data P).mixed_eq hz (L.nonnegative z) _
    (Physical.variance_pos D L.p hz.1 hz.2).le h

theorem current (g : smoothCompactTests) :
    Strong (D.model P).cylinder (fun n => (D.data P).current (L.pn n) g)
      ((D.data P).current L.p g) := by
  obtain ⟨ha,hb,he,hm⟩ := L.generator_fluxes
  exact (((V5.Tests.strong ha (priceTest g)).plus (V5.Tests.strong hb (boundedTest (dy g)))).plus
    (V5.Tests.strong he (factorTest g))).plus (V5.Tests.strong hm (boundedTest (dy (dx g))))

theorem current_eq (g : smoothCompactTests) :
    (D.data P).current L.p g =ᵐ[(D.model P).cylinder]
      fun z => L.p z * (D.data P).operator (Physical.variance D L.p z) g (point z) := by
  obtain ⟨ha,hm⟩ := L.effective_fluxes
  filter_upwards [ha,hm] with z hz hz'
  exact (D.data P).current_eq L.p g _ hz hz'

end Limit

end Sequence

end
end LSV.Calibration.CIR
