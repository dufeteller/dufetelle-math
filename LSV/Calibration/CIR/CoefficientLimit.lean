/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LinearLimit

/-!
# CIR drift, variance and normalized factor on the common extraction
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

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)


abbrev pn (n : ℕ) := F.density (L.σ n)

theorem positive (n : ℕ) : ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ L.pn n z :=
  ae_of_all _ (F.nonnegative _)

theorem limit_nonnegative : ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ L.p z :=
  ae_of_all _ L.nonnegative

theorem normalized :
    Strong (D.model P).cylinder
      (fun n z => (D.data P).normalized (point z)*L.pn n z)
      (fun z => (D.data P).normalized (point z)*L.p z) := by
  let a := (D.data P).scale.c (0,0)
  have ha : 0 < a := (D.data P).scale.positive _
  refine L.linear_limit ((D.data P).measurable_normalized.comp measurable_point)
    (inv_pos.mpr ha) (fun z hz => ?_)
  change |z.2/a| ≤ a⁻¹*(1+z.2)
  rw [abs_of_pos (div_pos hz ha),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha.le

theorem drift :
    Strong (D.model P).cylinder (fun n => (D.data P).driftFlux (L.pn n))
      ((D.data P).driftFlux L.p) := by
  have hk := P.hk
  have ht := P.ht
  refine L.linear_limit ((D.data P).mb.comp measurable_point)
    (show 0 < P.κ*(1+P.θ) by positivity) (fun z hz => ?_)
  change |P.κ*(P.θ-z.2)| ≤ _
  rw [abs_mul,abs_of_pos hk,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos ht,abs_of_pos hz]
  nlinarith

theorem variance :
    Strong (D.model P).cylinder (fun n => (D.data P).factorFlux (L.pn n))
      ((D.data P).factorFlux L.p) := by
  refine L.linear_limit (((D.data P).meta'.pow_const 2).comp measurable_point)
    (sq_pos_of_pos P.hs) (fun z hz => ?_)
  change |(P.σ*√z.2)^2| ≤ _
  rw [abs_of_nonneg (sq_nonneg _),mul_pow,sq_sqrt hz.le]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end Limit

end Sequence

end
end LSV.Calibration.CIR
