/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LinearSequence
import LSV.Calibration.CIR.LinearInequality
import LSV.Calibration.CIR.QuadraticConstruction

/-!
# A common signed energy estimate across smooth targets with one initial moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace Quadratic
open V5.Parabolic (Field)
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ} {K : ℝ≥0}

/-- Estimate (44) does not involve a uniform bound for the temporal scores. -/
theorem uniform_linear (P : Parameters) (D : Market) (hr : D.Spatial K) (hm : 2 ≤ m)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ (S : Plain.Scales) (B : ℝ), 0 < B ∧ ∃ J > (0:ℝ),
      ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A → Fisher.SpatialSecond D.T a →
      ∃ U : Construction (D.withTarget A) P μ m (.linear S), U.N ≤ B + J*U.signed := by
  obtain ⟨S,hμ,_,_,_,_,_,hS⟩ := plain_potential hy hi
  obtain ⟨R,hR⟩ := hS P
  have hd (y : ℝ) (hy : 0 < y) : (S.barrier P).drift y ≤ R := hR y hy.le
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min P.positive (by norm_num : (0:ℝ) < 1/2))
  let C := max (∫ z, S.potential.U z.2 ∂(μ : Measure (ℝ × ℝ))) R
  obtain ⟨B,hB,J,hJ,hu⟩ := D.linear_inequality P hr hm hi C α
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  refine ⟨S,B,hB,J,hJ,?_⟩
  intro a A ha hs
  obtain ⟨F,β,hw,he,hb,hp,hαF,hβ⟩ := linear_sequence P (D.withTarget A) S φ
    (D.withTarget_spatial hr) hm hμ hd hα hα' hs
  obtain ⟨h⟩ := F.limit_exists hφ
  obtain ⟨L,hL⟩ := h.weak_solution hφ hx
  obtain ⟨E,hE⟩ := hu A ha hφ F hw hp hαF (by rw [he];exact le_max_left ..)
    (fun y hy => by rw [hb];exact (hd y hy).trans (le_max_right ..)) hβ h hL
  exact ⟨⟨φ,hφ,F,hw,he,hp,β,hβ,h,L,hL,E⟩,hE⟩

end Quadratic

end
end LSV.Calibration.CIR
