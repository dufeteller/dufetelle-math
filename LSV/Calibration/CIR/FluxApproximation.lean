/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxSeries

/-!
# A dyadic price-flux criterion with distributional spatial derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
open V5.Parabolic (Field)
namespace Flux
variable {T p s ε : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {J : Field} {m : ℕ}


def line (f : Field) (t x : ℝ) := f (t,x)

def cost (p s : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (J : Field)
    (U V : ℕ → Field) (n : ℕ) (t : ℝ) :=
  amount p s n (Q t : Measure ℝ) (line J t) (line (U n) t) (line (V n) t)

/-- In (6.3) the approximating flux is qU and its derivative is qV.
The power and square in cost are taken after dividing out the two scales. -/
structure Approximation (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (J : Field) (m : ℕ) where
  p : ℝ
  s : ℝ
  exponent : 2 < p
  gain : 1/2+1/p < s
  q : PriceDensity T Q
  U : ℕ → Field
  V : ℕ → Field
  initial : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    Integrable (line J t) (Q t : Measure ℝ) ∧
    Integrable (fun x => |J (t,x)|^p) (Q t : Measure ℝ)
  derivative : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    SectionDerivative univ (fun x => q.q (t,x)*U n (t,x)) (fun x => q.q (t,x)*V n (t,x)) ∧
    Integrable (line (U n) t) (Q t : Measure ℝ) ∧
    Integrable (line (V n) t) (Q t : Measure ℝ) ∧
    Integrable (fun x => |error s n (line J t) (line (U n) t) x|^p) (Q t : Measure ℝ) ∧
    Integrable (fun x => slope s n (line (V n) t) x^2) (Q t : Measure ℝ)
  moment_bound : IntegrableOn (fun t => t^m * moment p (Q t : Measure ℝ) (line J t)) (Ioc 0 T)
  costs : ∀ n, IntegrableOn (fun t => t^m * cost p s Q J U V n t) (Ioc 0 T)
  bound : ∃ K : ℝ, ∀ n, (∫ t in Ioc 0 T, t^m * cost p s Q J U V n t) ≤ K

namespace Approximation
variable (G : Approximation T Q J m)

def source (t : ℝ) := t^m * bill G.p G.s (Q t : Measure ℝ) (line J t)
  (fun n => line (G.U n) t) (fun n => line (G.V n) t)

theorem estimates :
    IntegrableOn G.source (Ioc 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Section G.p G.s (Q t : Measure ℝ) (line J t)
      (fun n => line (G.U n) t) (fun n => line (G.V n) t) := by
  obtain ⟨K,hK⟩ := G.bound
  obtain ⟨hl,hu⟩ := fee_series G.gain (fun _ _ => amount_nonneg) G.costs hK
  constructor
  · refine ((G.moment_bound.const_mul (fee G.p G.s 0)).add (hu.const_mul 2)).congr ?_
    filter_upwards with t
    unfold source bill
    simp only [Pi.add_apply]
    ring
  filter_upwards [ae_restrict_mem measurableSet_Ioc,G.initial,ae_all_iff.mpr G.derivative,hl]
    with t ht hi hd hs
  refine ⟨hi.1,hi.2,fun n => ?_,hs⟩
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := hd n
  exact ⟨h₁,h₂,h₃,h₄,fun hf => Score.line_parts G.q ht h hf⟩

end Approximation

end Flux

end
end LSV.Calibration.CIR
