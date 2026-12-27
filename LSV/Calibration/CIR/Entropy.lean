/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Mean
import LSV.Calibration.CIR.Moving

/-!
# Finite potential and entropy on each fibre and their exact sum
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

def work (w : Inputs ι) :=
  (∑ i, w.2.1 i * A.mean (boundedTest (A.test i)) w) - (A.slice w).psi

def logRatio (w : Inputs ι) (y : ℝ) :=
  log ((A.slice w).u y / ((A.slice w).L * y^(A.P.ν-1)))

def entropy (w : Inputs ι) :=
  ∫ y, (A.slice w).u y * (A.U.mode.w y * A.logRatio w y) ∂ray

variable (w : Inputs ι)

theorem logRatio_eq {y : ℝ} (hy : 0 < y) :
    A.logRatio w y = (A.slice w).exponent (A.slice w).psi y := by
  let S := A.slice w
  have := S.L_pos
  change log (S.u y / (S.L*y^(S.ν-1))) = S.exponent S.psi y
  rw [Slice.u,Slice.raw,← mul_assoc,mul_div_cancel_left₀ _ (by positivity),log_exp]

theorem work_eq :
    A.work w = ∫ y, (A.slice w).u y * (A.z w.2.1 w.2.2 y - (A.slice w).psi) ∂ray := by
  let S := A.slice w
  let G (i : ι) (y : ℝ) := w.2.1 i * (S.u y * boundedTest (A.test i) (w.2.2,y))
  have hi (i : ι) : Integrable (G i) ray :=
    (A.mean_integrable (boundedTest (A.test i)) w).const_mul _
  have he : (fun y => S.u y * (A.z w.2.1 w.2.2 y - S.psi)) =
      fun y => (∑ i, G i y) - S.u y * S.psi := by
    funext y
    rw [mul_sub,z,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he,integral_sub (integrable_finsetSum _ fun i _ => hi i) (S.integrable.mul_const _),
    integral_finsetSum _ fun i _ => hi i,integral_mul_const,S.probability,one_mul]
  simp only [G,integral_const_mul,work,mean,S]

theorem log_split (y : ℝ) (hy : 0 < y) :
    w.1.val * ((A.slice w).u y * (A.U.mode.w y * A.logRatio w y)) =
      (A.slice w).u y * (A.z w.2.1 w.2.2 y - (A.slice w).psi) -
        2*((A.slice w).u y * (A.U.U y/2)) := by
  rw [A.logRatio_eq w hy]
  let S := A.slice w
  have hw := (S.mode.bounds hy).1
  have ht := S.thermal
  change S.τ * (S.u y * (S.mode.w y * ((S.F y - S.psi)/(S.τ*S.mode.w y)))) = _
  rw [mul_left_comm,← mul_assoc S.τ,mul_div_cancel₀ _ (mul_pos ht hw).ne']
  change S.u y * (A.z w.2.1 w.2.2 y - A.U.U y - S.psi) =
    S.u y * (A.z w.2.1 w.2.2 y - S.psi) - 2*(S.u y * (A.U.U y/2))
  ring

theorem entropy_integrable :
    Integrable (fun y => (A.slice w).u y * (A.U.mode.w y * A.logRatio w y)) ray := by
  have ht : 0 < w.1.val := w.1.2
  refine (((A.upper_integrable w).sub ((A.potential_integrable w).const_mul 2)).const_mul
    w.1.val⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Pi.sub_apply,← A.log_split w y hy,inv_mul_cancel_left₀ ht.ne']

theorem work_split : A.work w = w.1.val*A.entropy w + 2*A.potential w := by
  rw [A.work_eq,entropy,potential,← integral_const_mul,← integral_const_mul,
    ← integral_add ((A.entropy_integrable w).const_mul _) ((A.potential_integrable w).const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [A.log_split w y hy,sub_add_cancel]

theorem work_lower {T : ℝ} (ht : w.1.val ≤ T) :
    A.potential w ≤ A.work w + ∫ y, majorant A.P.ν T y ∂ray := by
  rw [A.work_eq,← integral_add (A.upper_integrable w)
    (majorant_integrable A.P.positive (w.1.property.trans_le ht))]
  exact integral_mono_ae (A.potential_integrable w)
    ((A.upper_integrable w).add (majorant_integrable A.P.positive (w.1.property.trans_le ht)))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => A.coercive w ht hy))

end Stage

end
end LSV.Calibration.CIR
