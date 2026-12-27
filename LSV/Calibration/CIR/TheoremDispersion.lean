/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionEnergy
import LSV.Calibration.CIR.TheoremFour

/-!
# Strong existence in the dispersion variant of Theorem 4, Section 10.6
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

/-- The selected sequence does not depend on either moment constant. -/
theorem theorem_four_dispersion.{u} (P : Parameters) (hp : 1 < p) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ (D : Market) {k : ℝ≥0}, D.Spatial k →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)},
      Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)) →
      (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2) →
      ∀ hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)),
      ∀ m : ℕ, M ≤ m → ∃ F : Family D P μ m,
        (∀ n, F.a n = average D.a (Flux.radius n)) ∧
        ∀ K c, 0 < c → F.Moment p K → (∀ n, (F.U n).Dispersion c) →
          F.Bounded ∧ Family.Realized.{u} F hi := by
  obtain ⟨s⟩ := Dynamic.tuning (le_refl ((1:ℝ)/2)) (by linarith : 2*(1/2) < p)
    (Construction.decay_pos P)
  have he : 2 ≤ Construction.threshold s := le_max_of_le_right (by linarith [s.large])
  refine ⟨_,he,?_⟩
  intro D k hr μ hx hy hi m hm
  have hm' : 2 ≤ m := by exact_mod_cast he.trans hm
  obtain ⟨B,hB,J,hJ,hv⟩ := Quadratic.uniform P D hr hm' hx hy hi
  let A (n : ℕ) := elliptic D.H (Flux.radius_pos n)
  have he (n : ℕ) := same D.H (Flux.radius_pos n)
  have hs (n : ℕ) := second D.H (Flux.radius_pos n)
  choose U hU using fun n => hv (A n) (he n) (hs n)
  let F : Family D P μ m := ⟨_,A,he,hs,fun n _ => error D.H (Flux.radius_pos n),U⟩
  refine ⟨F,fun _ => rfl,?_⟩
  intro K c hc hK hd
  obtain ⟨C,hC⟩ := Construction.dispersion_energy s D K B J hJ hc hi hm
  have hb : F.Bounded := ⟨max 1 C,lt_max_of_lt_left one_pos,fun n =>
    (hC (A n) (he n) (U n) (hU n) (hK n) (hd n)).trans (le_max_right ..)⟩
  exact ⟨hb,F.realize hr hx hi (max_le_iff.mp hm).1 (by exact_mod_cast (show 1 ≤ m by omega)) hb⟩

end Regularization

end
end LSV.Calibration.CIR
