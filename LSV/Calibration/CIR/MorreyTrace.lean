/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyRectangle

/-!
# Comparison with a past slice of low spatial variation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}


def trace (U : Flow) (h x : ℝ) := ∫ t in Icc (-(h^2)) 0, |U.v (t,x)|

theorem trace_bound (U : Flow) (x : ℝ) (ht : t ∈ Icc (-(h^2)) 0) :
    |∫ s in Icc t 0, U.v (s,x)| ≤ trace U h x := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_mono_set (U.bv.integrable (measurable_id.prodMk measurable_const)).abs
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ hz => Icc_subset_Icc_left ht.1 hz)

theorem rectangle_bound (U : Flow) (ht : t ∈ Icc (-(h^2)) 0) (hh : h^2 ≤ 1) (hab : a ≤ b) :
    |∫ z in Icc a b, U.u (0,z) - U.u (t,z)| ≤ trace U h a + trace U h b := by
  erw [rectangle U ⟨le_trans (neg_le_neg hh) ht.1,ht.2⟩ hab,
    integral_sub (U.bv.integrable (measurable_id.prodMk measurable_const))
      (U.bv.integrable (measurable_id.prodMk measurable_const)),add_comm]
  exact (abs_sub _ _).trans (add_le_add (trace_bound U b ht) (trace_bound U a ht))

theorem past (U : Flow) (ht : t ∈ Icc (-(h^2)) 0) (hh : h^2 ≤ 1) (hab : a ≤ b)
    (hx : ∀ z ∈ Icc a b, |U.u (0,x)-U.u (0,z)| ≤ M)
    (hy : ∀ z ∈ Icc a b, |U.u (t,x)-U.u (t,z)| ≤ K) :
    (b-a)*|U.u (0,x)-U.u (t,x)| ≤ (b-a)*(M+K) + (trace U h a + trace U h b) := by
  let f z := U.u (0,z)-U.u (t,z)
  have hc : Continuous f := (U.cu 0).sub (U.cu t)
  have he : |∫ z in Icc a b, f x - f z| ≤ ∫ _ in Icc a b, M+K := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    dsimp only [f]
    rw [Real.norm_eq_abs,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hx z hz) (hy z hz))
  rw [integral_sub (integrable_const _) hc.integrableOn_Icc,setIntegral_const,setIntegral_const,
    Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,smul_eq_mul] at he
  have hu := abs_add_le ((b-a)*f x - ∫ z in Icc a b, f z) (∫ z in Icc a b, f z)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)] at hu
  refine hu.trans ?_
  exact add_le_add he (rectangle_bound U ht hh hab)

end Morrey

end
end LSV.Calibration.CIR
