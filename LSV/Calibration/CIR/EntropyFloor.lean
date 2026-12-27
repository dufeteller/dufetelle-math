/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Floor

/-!
# A common coercivity estimate for both modes in (4.5)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

def majorant (ν T y : ℝ) := T * (y^(ν-1)*exp (-((2*T)⁻¹*y)))

theorem majorant_integrable {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    Integrable (majorant ν T) ray :=
  (HestonPreparation.gamma_scaled_integrable _ _ hν
    (inv_pos.mpr (mul_pos two_pos hT))).const_mul _

private theorem scale_bound {D s T U y : ℝ} (hs : 0 < s) (ht : s ≤ T)
    (hy : 0 < y) (hu : 1+y ≤ U) :
    D * exp ((-D-U/2)/s) ≤ T * exp (-((2*T)⁻¹*y)) := by
  have hp := hs.trans_le ht
  rcases le_or_gt D 0 with hd|hd
  · exact (mul_nonpos_of_nonpos_of_nonneg hd (exp_pos _).le).trans (by positivity)
  have he : D * exp (-D/s) ≤ s := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm]
    exact (div_le_iff₀ hs).mp (by linarith [add_one_le_exp (D/s)])
  rw [sub_div,exp_sub,div_eq_mul_inv (exp _),← mul_assoc,← exp_neg]
  refine mul_le_mul (he.trans ht) (exp_le_exp.mpr ?_) (exp_pos _).le hp.le
  rw [neg_le_neg_iff,inv_mul_eq_div,div_div]
  exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (w : Inputs ι)

theorem coercive {T y : ℝ} (ht : w.1.val ≤ T) (hy : 0 < y) :
    (A.slice w).u y * (A.U.U y/2) ≤
      (A.slice w).u y * (A.z w.2.1 w.2.2 y - (A.slice w).psi) + majorant A.P.ν T y := by
  let S := A.slice w
  let D := A.U.U y/2 - (A.z w.2.1 w.2.2 y - S.psi)
  have hw := S.mode.bounds hy
  have hs := mul_pos S.thermal hw.1
  have hu := (mul_le_of_le_one_right S.thermal.le hw.2).trans ht
  have he : S.F y - S.psi = -D-A.U.U y/2 := by
    change A.z w.2.1 w.2.2 y - A.U.U y - S.psi = _
    unfold D
    ring
  have hb := scale_bound (D := D) hs hu hy (A.U.growth y hy.le)
  rw [← he] at hb
  rw [← sub_le_iff_le_add',← mul_sub]
  change S.u y * D ≤ majorant S.ν T y
  have hn : 0 ≤ majorant S.ν T y := by
    have := hs.trans_le hu
    unfold majorant
    positivity
  calc S.u y * D = S.L * (y^(S.ν-1) * (D * exp (S.exponent S.psi y))) := by
        unfold Slice.u Slice.raw
        ring
       _ ≤ S.L * majorant S.ν T y := by
        apply mul_le_mul_of_nonneg_left _ S.L_pos.le
        rw [majorant,mul_left_comm T]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
       _ ≤ _ := mul_le_of_le_one_left hn S.L_le_one

def potential (w : Inputs ι) := ∫ y, (A.slice w).u y * (A.U.U y/2) ∂ray

theorem upper_integrable :
    Integrable (fun y => (A.slice w).u y * (A.z w.2.1 w.2.2 y - (A.slice w).psi)) ray := by
  let S := A.slice w
  refine S.integrable.mul_bdd ?_
    (ae_of_all _ fun y => (norm_sub_le _ _).trans (add_le_add (A.bound _ _ y) le_rfl))
  exact ((A.continuous_z.measurable.comp
    (measurable_const (a := w) |>.prodMk measurable_id)).sub measurable_const).aestronglyMeasurable

theorem potential_integrable :
    Integrable (fun y => (A.slice w).u y * (A.U.U y/2)) ray := by
  have he := (A.upper_integrable w).add (majorant_integrable A.P.positive w.1.property)
  refine he.mono' ((A.slice w).integrable.aestronglyMeasurable.mul
    (A.U.measurable.div_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  have hp := (A.slice w).u_pos hy
  have hu := A.U.growth y hy.le
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (by linarith [hy.le]))]
  exact A.coercive w le_rfl hy

theorem potential_bound {T : ℝ} (ht : w.1.val ≤ T) :
    A.potential w ≤ A.cap w.2.1 - (A.slice w).psi + ∫ y, majorant A.P.ν T y ∂ray := by
  have hi := (A.slice w).integrable.mul_const (A.cap w.2.1 - (A.slice w).psi)
  have hj := majorant_integrable A.P.positive (w.1.property.trans_le ht)
  refine (integral_mono_ae (A.potential_integrable w) (hi.add hj) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (A.coercive w ht hy).trans (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub ((le_abs_self _).trans (A.bound ..)) le_rfl) ((A.slice w).u_pos hy).le) le_rfl)
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_mul_const,Slice.probability,one_mul]

end Stage
end
end LSV.Calibration.CIR
