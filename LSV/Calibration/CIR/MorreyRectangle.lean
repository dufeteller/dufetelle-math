/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.InteriorGradient

/-!
# The elementary rectangle identity for a one-dimensional divergence flow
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


theorem rectangle (U : Flow) (ht : t ∈ time 1) (hab : a ≤ b) :
    (∫ x in Icc a b, U.u (0,x) - U.u (t,x)) =
    ∫ w in Icc t 0, U.v (w,b) - U.v (w,a) := by
  have hi : Integrable U.p ((volume.restrict (Icc t 0)).prod (volume.restrict (Icc a b))) :=
    U.bp.integrable measurable_id
  have he (x : ℝ) : U.u (0,x) - U.u (t,x) = ∫ s in Icc t 0, U.p (s,x) := by
    rw [U.dt _ ht _ ⟨by norm_num,le_rfl⟩ x,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ht.2]
  simp_rw [he]
  refine ((integral_prod_symm U.p hi).symm.trans (integral_prod U.p hi)).trans ?_
  apply integral_congr_ae
  filter_upwards with w
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => U.dv w z) ((U.cp w).intervalIntegrable _ _)

theorem line_cost (U : Flow) {l r : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (t : ℝ) :
    |U.u (t,x) - U.u (t,y)| ≤ ∫ z in Icc l r, |U.g (t,z)| := by
  have hg : Continuous (fun z => U.g (t,z)) := U.cg.comp (continuous_const.prodMk continuous_id)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => U.u (t,z)) (f' := fun z => U.g (t,z)) (a := y) (b := x)
    (fun z _ => U.dx t z) (hg.intervalIntegrable _ _)
  rw [← he,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc ..).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_mono_set hg.abs.integrableOn_Icc (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ hz => ⟨(le_min hy.1 hx.1).trans hz.1.le,hz.2.trans (max_le hy.2 hx.2)⟩)

theorem small_value {f : ℝ → ℝ} (hi : IntegrableOn f (Icc a b))
    (h : (∫ x in Icc a b, f x) < (b-a)*M) (ha : a ≤ b) :
    ∃ x ∈ Icc a b, f x ≤ M := by
  by_contra! hh
  have he := integral_mono_ae (integrable_const M) hi
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => (hh x hx).le)
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ha),smul_eq_mul] at he
  exact h.not_ge he

end Morrey

end
end LSV.Calibration.CIR
