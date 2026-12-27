/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TimeAbsorption

/-!
# Quadratic temporal and spatial score budgets for every integer power at least two
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (PriceDensity SectionDerivative)
namespace Score
variable {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {m : ℕ}

theorem raise_power (hm : 2 ≤ m) {f : ℝ → ℝ}
    (hi : IntegrableOn (fun s => s^2*f s) (Ioc 0 T)) :
    IntegrableOn (fun s => s^m*f s) (Ioc 0 T) := by
  have he : (fun s => s^m*f s) = fun s => s^2*f s*s^(m-2) := by
    funext s
    rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hm]
  rw [he]
  refine hi.mul_bdd (measurable_id.pow_const (m-2)).aestronglyMeasurable
    (c := T^(m-2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change ‖t^(m-2)‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  exact pow_le_pow_left₀ ht.1.le ht.2 _

variable {d : V5.Data} (H : V5.Target d) (q : PriceDensity d.T Q)
include H in
theorem score_square (hQ : V5.PriceEquation d.a d.T Q) (hm : 2 ≤ m) :
    (∀ᵐ s ∂volume.restrict (Ioc 0 d.T), SectionDerivative univ
      (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x)) ∧
        Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ)) ∧
    IntegrableOn (fun s => s^m*square Q q.score s) (Ioc 0 d.T) := by
  obtain ⟨_,_,h⟩ := H.elliptic.scores d.T_pos (by norm_num : (1:ℝ) ≤ 2)
  have he := (h hQ q).2
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at he
  have hi := (moments H q hQ (by norm_num : (1:ℝ) ≤ 2)).2.2
  simp only [V5.scorePower,Real.rpow_two,sq_abs] at he hi
  exact ⟨he,raise_power hm hi⟩

end Score

end
end LSV.Calibration.CIR
