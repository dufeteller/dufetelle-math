/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FixedExistence
import LSV.Calibration.CIR.LinearConstruction
import LSV.Calibration.CIR.FamilySolution

/-!
# Strong limits of smooth solutions with one initial moment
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


/-- Select the potential before choosing a smooth target. Only the time scores
of individual targets enter the existence argument. -/
theorem select_linear (P : Parameters) (D : Market) (hr : D.Spatial k) (hm : 2 ≤ m)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ (S : Plain.Scales) (B : ℝ), 0 < B ∧ ∃ J > (0:ℝ),
      ∃ F : Family D P μ m (.linear S),
        (∀ n, F.a n = average D.a (Flux.radius n)) ∧
        ∀ n, (F.U n).N ≤ B + J*(F.U n).signed := by
  obtain ⟨S,B,hB,J,hJ,hv⟩ := Quadratic.uniform_linear P D hr hm hx hy hi
  let A (n : ℕ) := elliptic D.H (Flux.radius_pos n)
  have he (n : ℕ) := same D.H (Flux.radius_pos n)
  have hs (n : ℕ) := second D.H (Flux.radius_pos n)
  choose U hU using fun n => hv (A n) (he n) (hs n)
  exact ⟨S,B,hB,J,hJ,⟨_,A,he,hs,fun n _ => error D.H (Flux.radius_pos n),U⟩,fun _ => rfl,hU⟩

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {B J : ℝ}

/-- Absorb an arbitrarily small multiple of the dissipation in (44). -/
theorem absorb (hJ : 0 < J) (h : ∀ n, (F.U n).N ≤ B + J*(F.U n).signed)
    (hs : ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ n, (F.U n).signed ≤ ε*(F.U n).N+C) :
    F.Bounded := by
  obtain ⟨C,hC⟩ := hs (1/(2*J)) (by positivity)
  refine ⟨max 1 (2*(B+J*C)),lt_max_of_lt_left one_pos,fun n => ?_⟩
  apply le_trans _ (le_max_right ..)
  have h₁ := (h n).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hC n) hJ.le) B)
  rw [mul_add,← mul_assoc,show J*(1/(2*J)) = 1/2 by field_simp] at h₁
  linarith

theorem strong.{u} (hr : D.Spatial k)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))
    (hm : P.ν ≤ m) (hm₁ : 1 ≤ (m:ℝ)) (hN : F.Bounded) :
    Extension.StrongCalibration.{u} D P μ := by
  obtain ⟨L⟩ := F.extract hi
  obtain ⟨H⟩ := L.joint hi hm hm₁ hN
  obtain ⟨q,_⟩ := ((D.target P).scalar_proposition μ).2
  exact Extension.strong_of_curve (H.curve hi q) (H.balanced hi q) hr hx (H.strip_energy hi q hN)

end Family

end Regularization

end
end LSV.Calibration.CIR
