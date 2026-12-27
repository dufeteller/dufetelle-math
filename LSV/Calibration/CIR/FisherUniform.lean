/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherTotal

/-!
# A uniform weighted L² estimate from linear bounds on the commutators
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


def smoothed (Q : ℝ → ProbabilityMeasure ℝ) (b : Field) (δ : ℝ) :=
  averageLaw Q (kernel δ) b

/-- Linear estimates to check for a regularized scalar equation. The
curvature and velocity are measured relative to R, the time derivative
of the smoothed scalar law. -/
def Controlled (κ B δ : ℝ) (q : PriceDensity T Q) (b R : Field) : Prop :=
  ∃ X XX V Y, Regular T (smoothed Q b δ) X XX V Y ∧
    ∀ᵐ z ∂plane T, Dominated κ B (base δ Q z) (small δ q z) (large δ q z)
      (smoothed Q b δ z) (X z) (XX z) (V z) (R z)

include H in
theorem uniform (hk : 0 < κ) {B : ℝ} {b : Field} (hb : Bdd b)
    (hδ : 0 < δ) (he : 0 < ε) {R : Field} (hr : Measurable R)
    (hc : Controlled κ B δ q b R) :
    MemLp (scaled (smoothed Q b δ) R ε) 2 (plane d.T) ∧
    (∫ z, scaled (smoothed Q b δ) R ε z^2 ∂plane d.T) ≤ bill κ B b q hQ.1 / (κ^3/4) := by
  obtain ⟨X,XX,V,Y,h,hc⟩ := hc
  obtain ⟨hi,ht⟩ := total H q hQ hδ κ B hb
  rw [← ht]
  apply h.budget hk he hr hi
  filter_upwards [hc,Measure.quasiMeasurePreserving_fst.ae (source_sections H q hQ)] with z hz hs
  exact shell_estimates q hδ hk hs hz

end Fisher

end
end LSV.Calibration.CIR
