/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootSegment

/-!
# Integrating a sliding interval inside a larger price window
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Window
variable {a b h : ℝ} {f : ℝ → ℝ}

theorem shift (hab : a ≤ b) (d : ℝ) :
    (∫ x in Ioc a b, f (x+d)) = ∫ x in Ioc (a+d) (b+d), f x := by
  rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (add_le_add_left hab d)]

theorem shift_integrable (hab : a ≤ b) {d : ℝ}
    (hi : IntegrableOn f (Ioc (a+d) (b+d))) :
    IntegrableOn (fun x => f (x+d)) (Ioc a b) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    IntervalIntegrable.comp_add_right_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (add_le_add_left hab d)]
  exact hi

theorem shift_bound (hab : a ≤ b) (hp : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn f (Ioc a (b+1))) {d : ℝ} (hd : d ∈ Icc 0 1) :
    IntegrableOn (fun x => f (x+d)) (Ioc a b) ∧
    (∫ x in Ioc a b, f (x+d)) ≤ ∫ x in Ioc a (b+1), f x := by
  have hs : Ioc (a+d) (b+d) ⊆ Ioc a (b+1) :=
    Ioc_subset_Ioc (le_add_of_nonneg_right hd.1) (add_le_add_right hd.2 _)
  rw [shift hab]
  exact ⟨shift_integrable hab (hi.mono_set hs),setIntegral_mono_set hi
    (ae_of_all _ hp) (ae_of_all _ hs)⟩

theorem sliding (hab : a ≤ b) (hh : h ∈ Icc 0 1) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn f (Ioc a (b+1))) :
    IntegrableOn (fun x => ∫ z in Ioc x (x+h), f z) (Ioc a b) ∧
    (∫ x in Ioc a b, ∫ z in Ioc x (x+h), f z) ≤ h*(∫ z in Ioc a (b+1), f z) := by
  let G (p : ℝ × ℝ) := f (p.2+p.1)
  have he (x : ℝ) : (∫ u in Ioc 0 h, G (u,x)) = ∫ z in Ioc x (x+h), f z := by
    dsimp only [G]
    simp_rw [add_comm x]
    rw [shift hh.1,zero_add]
  have hg (u : ℝ) (hu : u ∈ Ioc 0 h) := shift_bound hab hp hi
    (show u ∈ Icc 0 1 from ⟨hu.1.le,hu.2.trans hh.2⟩)
  have mg : Measurable G := hm.comp (measurable_snd.add measurable_fst)
  have hj : Integrable G ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Ioc a b))) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).mpr
      ⟨(ae_restrict_mem measurableSet_Ioc).mono fun u hu => (hg u hu).1,?_⟩
    refine Integrable.of_bound (mg.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (∫ z in Ioc a (b+1), f z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [G,Real.norm_of_nonneg (hp _)]
    exact (hg u hu).2
  simp_rw [← he]
  refine ⟨hj.integral_prod_right,?_⟩
  rw [← integral_prod_symm G hj,integral_prod G hj]
  refine (integral_mono_ae hj.integral_prod_left (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => (hg u hu).2)).trans_eq ?_
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real,volume_real_Ioc,
    sub_zero,max_eq_left hh.1,smul_eq_mul]

end Window

end
end LSV.Calibration.CIR
