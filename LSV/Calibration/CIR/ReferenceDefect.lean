/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceEnvelope

/-!
# The extra constant in the spatial commutator cancels exactly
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


def first (Q : ℝ → ProbabilityMeasure ℝ) (δ : ℝ) :=
  averageLaw Q (deriv (kernel δ)) (fun _ => 1)
def second (Q : ℝ → ProbabilityMeasure ℝ) (δ : ℝ) :=
  averageLaw Q (deriv (deriv (kernel δ))) (fun _ => 1)

variable {q} {t : ℝ}

theorem Section.curvature (h : Section d q t) (hδ : 0 < δ) (x c : ℝ) :
    d.a (t,x)*second Q δ (t,x) - 2*rate H Q δ (t,x) =
      ∫ y, kernel δ (x-y)*(-c*q.score (t,y)) +
        deriv (kernel δ) (x-y)*(d.a (t,x)*q.score (t,y)-Score.J d q (t,y)+c)
        ∂(Q t : Measure ℝ) := by
  let k := kernel δ
  have hc := kernel_smooth δ
  have hk := kernel_compact hδ
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have ha := convolution_integrable hc.continuous hk h.first x
  have hb := convolution_integrable hd.continuous hk.deriv h.first x
  have hu := convolution_integrable hd.continuous hk.deriv h.flux x
  have hv := convolution_integrable hd.continuous hk.deriv (integrable_const
    (μ := (Q t : Measure ℝ)) (1:ℝ)) x
  have he : (∫ y, k (x-y)*q.score (t,y) ∂(Q t : Measure ℝ)) =
      ∫ y, deriv k (x-y)*1 ∂(Q t : Measure ℝ) := (h.unit_parts hc hk x).symm
  have he' (y : ℝ) :
      k (x-y)*(-c*q.score (t,y)) + deriv k (x-y)*(d.a (t,x)*q.score (t,y)-Score.J d q (t,y)+c)
      = -c*(k (x-y)*q.score (t,y)) +
        (d.a (t,x)*(deriv k (x-y)*q.score (t,y)) - deriv k (x-y)*Score.J d q (t,y) +
          c*(deriv k (x-y)*1)) := by ring
  rw [second,h.unit_parts hd hk.deriv,Section.rate_eq H h hδ]
  unfold averageLaw scalarMeasureConvolution
  unfold k at he he'
  simp_rw [he']
  have hbu : Integrable (fun y => d.a (t,x)*(deriv (kernel δ) (x-y)*q.score (t,y)) -
      deriv (kernel δ) (x-y)*Score.J d q (t,y)) (Q t : Measure ℝ) := (hb.const_mul _).sub hu
  rw [integral_add (ha.const_mul _) (hbu.fun_add (hv.const_mul _)),
    integral_add hbu (hv.const_mul _),
    integral_sub (hb.const_mul _) hu,integral_const_mul,integral_const_mul,integral_const_mul,he]
  ring

def allowance (H : V5.Target d) (K : ℝ) := 1 + |H.K| + |H.amax| + |K|
theorem allowance_pos (K : ℝ) : 0 < allowance H K := by unfold allowance; positivity

end Fisher

end
end LSV.Calibration.CIR
