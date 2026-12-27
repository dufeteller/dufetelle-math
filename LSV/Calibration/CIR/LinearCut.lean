/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Confinement

/-!
# Sublinear cost of truncating any multiplier with linear growth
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


variable {c : Cylinder → ℝ} {C : ℝ} (hC : 0 < C)
  (hb : ∀ z : Cylinder, 0 < z.2 → |c z| ≤ C*(1+z.2))

include hC hb in
theorem linear_cut {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Cylinder, 0 < z.2 → |c z| ≤ K + δ*F.weight z := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (F.superlinear.eventually (eventually_ge_atTop (2*C/δ)))
  let M := max 1 R
  have hm : 1 ≤ M := le_max_left _ _
  have hp : 0 < C*(1+M) := mul_pos hC (by linarith)
  refine ⟨_,hp,fun z hz => (hb z hz).trans ?_⟩
  rcases le_total z.2 M with h|h
  · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hC.le).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (abs_nonneg _)))
  refine (le_add_of_nonneg_left hp.le).trans' ?_
  have hh := (div_le_div_iff₀ hd hz).mp (hR _ ((le_max_right _ _).trans h))
  have hi := mul_le_mul_of_nonneg_left (le_abs_self (F.U.U z.2)) hd.le
  unfold weight
  nlinarith only [hh,hi,mul_le_mul_of_nonneg_left (hm.trans h) hC.le]

include hC hb in
theorem linear_integrable (hc : Measurable c) {p : Cylinder → ℝ} (hm : Measurable p)
    (hp : ∀ z, 0 ≤ p z) (hi : Integrable (fun z => F.weight z*p z) (D.model P).cylinder) :
    Integrable (fun z => c z*p z) (D.model P).cylinder := by
  apply (hi.const_mul C).mono' (hc.mul hm).aestronglyMeasurable
  filter_upwards [(D.model P).ae_domain] with z hz
  have hy : 0 < z.2 := hz.2
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (hp z),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hb z hy).trans (mul_le_mul_of_nonneg_left
    ((F.U.growth _ hy.le).trans (le_abs_self _)) hC.le)) (hp z)

end Sequence

end
end LSV.Calibration.CIR
