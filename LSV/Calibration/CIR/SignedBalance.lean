/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedSource

/-!
# Integration of (6.2) with the signed temporal pairing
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

open V5.Parabolic (Field)

variable {K : ℝ≥0} {C δ : ℝ} {β : Field}


def fixedCost (K : ℝ≥0) (C δ : ℝ) :=
  (∫ z, F.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + 1 + D.offset P F.m +
    (∫ _ in Ioc (0:ℝ) D.T, D.plainConstant P K F.m C F.α δ) +
    D.mixedFactor P K δ*(∫ s in Ioc (0:ℝ) D.T, s^F.m*Score.square F.Z.Q F.q.score s)

theorem signed_balance (hw : F.U.mode = .plain) (hr : D.Spatial K) (hd : 0 < δ)
    (hc : 4*δ ≤ D.coercivity P) (hv : ∀ y > 0, F.B.drift y ≤ C)
    (hβ : Score.TimeScore D.T F.Z.Q β) (n : ℕ) :
    2*δ*(∫ s in Ioc 0 D.T, F.spend n s) ≤ F.fixedCost K C δ +
      D.heatFactor P F.m F.α δ*(∫ z, F.rankMean n z ∂F.prices) +
      (∫ z, β z*F.rankLog n z ∂F.paid) := by
  obtain ⟨hg,hh⟩ := F.signed_source hw hr hd hc hv hβ n
  obtain ⟨hu,h₀,hs,hi,_⟩ := F.valid n
  have hb : 0 ≤ (∫ z, F.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + 1 + D.offset P F.m +
      ∫ s in Ioc 0 D.T, F.source K C δ β n s :=
    (F.J n).signed_horizon (F.u n) F.equation hu hs h₀ F.initial hg hh
  have h₁ : IntegrableOn (fun _ => D.plainConstant P K F.m C F.α δ) (Ioc 0 D.T) :=
    integrable_const _
  obtain ⟨hm,hem⟩ := F.price_integral (F.rankMean_budget n).1
  obtain ⟨hj,hej⟩ := F.price_integral (F.work_integrable hw hβ n)
  have hq := (Score.score_square (D.target P) F.q F.equation F.power).2
  have h₂ := hm.const_mul (D.heatFactor P F.m F.α δ)
  have h₃ := hq.const_mul (D.mixedFactor P K δ)
  have h₄ : IntegrableOn (fun t => 2*δ*F.spend n t) (Ioc 0 D.T) := hi.const_mul (2*δ)
  unfold source at hb
  erw [integral_sub (((h₁.add h₂).add h₃).add hj) h₄,integral_add ((h₁.add h₂).add h₃) hj,
    integral_add (h₁.add h₂) h₃,integral_add h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul] at hb
  have he : (∫ z, β z*F.rankLog n z ∂F.paid) =
      ∫ t in Ioc 0 D.T, ∫ x, F.work β n (t,x) ∂(F.Z.Q t : Measure ℝ) :=
    (F.paid_transfer _).2.trans hej
  rw [fixedCost,hem,he]
  linarith! only [hb]

end Sequence

end
end LSV.Calibration.CIR
