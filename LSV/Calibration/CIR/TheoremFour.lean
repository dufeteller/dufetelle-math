/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilySolution
import LSV.Calibration.CIR.CurveStrong

/-!
# Theorem 4. Conditional strong existence for a Lipschitz target under (M)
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


open Reference.Curve (Unique StronglyRealizable)

namespace Family

/-- All conclusions refer to the same selected curve and path law. -/
def Realized.{u} (F : Family D P μ m)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) : Prop :=
  ∃ (L : F.Narrow) (H : L.Joint) (q : PriceDensity D.T ((D.target P).prices μ)),
    let h := H.curve hi q
    (∀ g t, t ∈ Icc 0 D.T → V5.Tests.value g (L.law t) = (D.data P).rhs μ H.p g t) ∧
    StripEnergy D P q.q H.p .plain ∧
    ∃ Q, h.WeakSolution Q ∧
      ∀ c : Convention D, Unique.{u} h Q c ∧ StronglyRealizable.{u} h Q c

theorem realize.{u} (F : Family D P μ m) (hr : D.Spatial k)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)))
    (hm : P.ν ≤ m) (hm₁ : 1 ≤ (m:ℝ)) (hN : F.Bounded) : Realized.{u} F hi := by
  obtain ⟨L⟩ := F.extract hi
  obtain ⟨H⟩ := L.joint hi hm hm₁ hN
  obtain ⟨q,_⟩ := ((D.target P).scalar_proposition μ).2
  obtain ⟨Q,hQ⟩ := H.weak_solution hi q hx
  have he := H.strip_energy hi q hN
  exact ⟨L,H,q,fun g _ ht => H.equation hi g ht,he,Q,hQ,hQ.strong_plain hr he⟩

end Family

/-- Choose the regularizations before testing the inverse-moment hypothesis.
The threshold for the time power is independent of the market and initial law. -/
theorem theorem_four.{u} (P : Parameters) (hp : 2 < p) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ (D : Market) {k : ℝ≥0}, D.Spatial k →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)},
      Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)) →
      (∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2) →
      ∀ hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)),
      ∀ m : ℕ, M ≤ m → ∃ F : Family D P μ m,
        (∀ n, F.a n = average D.a (Flux.radius n)) ∧
        ∀ K, F.Moment p K → F.Bounded ∧ Family.Realized.{u} F hi := by
  obtain ⟨M,hM,h⟩ := select P hp
  refine ⟨max M P.ν,hM.trans (le_max_left ..),?_⟩
  intro D k hr μ hx hy hi m hm
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨F,ha,hf⟩ := h D hr hx hy hi m hm₁
  refine ⟨F,ha,fun K hK => ?_⟩
  have hb := hf K hK
  exact ⟨hb,F.realize hr hx hi hm₂ (by linarith) hb⟩

end Regularization

end
end LSV.Calibration.CIR
