/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyDensity

/-!
# Simultaneous narrow and strong limits for the selected regularizations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))
  (hm : P.ν ≤ m) (hm₁ : 1 ≤ (m:ℝ)) (hN : F.Bounded)


structure Joint (L : F.Narrow) where
  p : Cylinder → ℝ
  measurable : Measurable p
  nonnegative : ∀ z, 0 ≤ p z
  density : Strong (D.model P).cylinder (fun n => F.density (L.σ n)) p
  slices : ∀ᵐ t ∂(D.model P).clock, (L.law t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw p t

include hi hm hm₁ hN in
theorem joint : Nonempty L.Joint := by
  obtain ⟨p,hp,hn,h⟩ := L.borel_limit hi hm hm₁ hN
  refine ⟨p,hp,hn,h,?_⟩
  let a := D.model P
  simp_rw [Model.sliceLaw_extended]
  refine density_slices_of_narrow_and_spaceTime_L1 a.clock (fun n => F.ν (L.σ n)) L.law
    (fun n => a.extended (F.density (L.σ n))) (a.extended p)
    (fun n => a.extended_integrable (h.2.1 n)) (a.extended_integrable h.1)
    (fun n => ae_of_all _ (a.extended_nonnegative (F.U _).h.nonnegative))
    (ae_of_all _ (a.extended_nonnegative hn)) ?_
    (a.ae_clock.mono fun t ht => L.narrow t ⟨ht.1.le,ht.2⟩) ?_
  · intro n
    filter_upwards [(F.U (L.σ n)).h.slices] with t ht
    exact ht.trans (a.sliceLaw_extended _ _)
  exact h.2.2.congr' (Eventually.of_forall fun _ => (a.extended_distance _ _).symm)

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
