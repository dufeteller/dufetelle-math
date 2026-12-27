/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingVelocity

/-!
# Regularity of the multiplier flow for the Fisher identity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable {b : Field} {s : ℝ}

namespace Transport
variable (A : Transport d)


include H hQ in
theorem velocity_integrable (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) :
    Integrable (A.velocity q k) (plane d.T) := by
  have hd := (contDiff_infty_iff_deriv.mp hc).2.continuous
  exact (average_integral hQ.1 hc.continuous.measurable
    (hc.continuous.integrable_of_hasCompactSupport hk) (A.source_meas q)
    (A.source_integrable H q hQ)).1.fun_add (average_integral hQ.1 hd.measurable
    (hd.integrable_of_hasCompactSupport hk.deriv) (A.drift_meas q)
    (A.drift_integrable H q hQ)).1

include H hQ in
theorem velocity_dx (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) :
    ∀ᵐ t ∂times d.T, ∀ x, HasDerivAt (fun y => A.velocity q k (t,y))
      (A.velocity q (deriv k) (t,x)) x := by
  have hu := A.source_integrable H q hQ
  have hv := A.drift_integrable H q hQ
  filter_upwards [(Measure.integrable_compProd_iff hu.aestronglyMeasurable).mp hu |>.1,
    (Measure.integrable_compProd_iff hv.aestronglyMeasurable).mp hv |>.1] with t ht hs
  intro x
  exact (signed_dx (s := t) (f := A.source q) (Q := Q) hc hk ht x).add
    (signed_dx (s := t) (f := A.drift q) (Q := Q)
      (contDiff_infty_iff_deriv.mp hc).2 hk.deriv hs x)

include H hQ in
theorem regular (hδ : 0 < δ) :
    Regular d.T (smoothed Q A.a δ)
      (averageLaw Q (deriv (kernel δ)) A.a)
      (averageLaw Q (deriv (deriv (kernel δ))) A.a)
      (A.velocity q (kernel δ)) (A.velocity q (deriv (kernel δ))) := by
  have hc := kernel_smooth δ
  have hk := kernel_compact hδ
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have h := A.mult.bound
  exact ⟨d.T_pos,A.mult.positive hδ _,
    V5.average_bdd hQ.1 hc.continuous hk h,V5.average_bdd hQ.1 hd.continuous hk.deriv h,
    V5.average_bdd hQ.1 he.continuous hk.deriv.deriv h,
    average_L1 hQ hd.continuous hk.deriv h,A.velocity_integrable H q hQ hc hk,
    A.velocity_integrable H q hQ hd hk.deriv,V5.average_dx Q hc hk h,V5.average_dx Q hd hk.deriv h,
    A.velocity_dx H q hQ hc hk,A.timed H q hQ hc hk,A.timed H q hQ hd hk.deriv⟩

end Transport

end Fisher

end
end LSV.Calibration.CIR
