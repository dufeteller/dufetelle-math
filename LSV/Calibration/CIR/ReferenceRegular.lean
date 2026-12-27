/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceCriterion

/-!
# Regularity of the spatial mollifications with multiplier one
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


include hQ in
theorem average_L1 (hc : Continuous k) (hk : HasCompactSupport k) (hf : Bdd f) :
    Integrable (averageLaw Q k f) (plane d.T) :=
  (average_integral hQ.1 hc.measurable (hc.integrable_of_hasCompactSupport hk)
    hf.meas (hf.integrable measurable_id)).1

include hQ in
theorem weighted_L1 (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) (hf : Bdd f) :
    Integrable (weighted Q f k) (plane d.T) :=
  ((average_L1 hQ (contDiff_infty_iff_deriv.mp hc).2.continuous hk.deriv hf).add
    (average_L1 hQ hc.continuous hk hf)).div_const _

include hQ in
theorem unit_regular (hδ : 0 < δ) :
    Regular d.T (smoothed Q (fun _ => 1) δ)
      (averageLaw Q (deriv (kernel δ)) (fun _ => 1))
      (averageLaw Q (deriv (deriv (kernel δ))) (fun _ => 1))
      (rate H Q δ) (weighted Q H.elliptic.coeff (deriv (deriv (kernel δ)))) := by
  have hc := kernel_smooth δ
  have hk := kernel_compact hδ
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have ha := H.elliptic.coeff_bdd
  have h := Bdd.const 1
  exact ⟨d.T_pos,(unit d.T).positive hδ _,
    V5.average_bdd hQ.1 hc.continuous hk h,V5.average_bdd hQ.1 hd.continuous hk.deriv h,
    V5.average_bdd hQ.1 he.continuous hk.deriv.deriv h,
    average_L1 hQ hd.continuous hk.deriv h,weighted_L1 hQ hd hk.deriv ha,
    weighted_L1 hQ he hk.deriv.deriv ha,V5.average_dx Q hc hk h,V5.average_dx Q hd hk.deriv h,
    ae_of_all _ (fun t => weighted_dx Q hd hk.deriv ha t),
    timed H hQ hc hk,timed H hQ hd hk.deriv⟩

end Fisher

end
end LSV.Calibration.CIR
