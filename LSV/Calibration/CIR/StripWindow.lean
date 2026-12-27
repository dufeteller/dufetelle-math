/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Strip

/-!
# Integrated price windows for the central term of (8.2)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Strip
variable (S : Strip D)


def window (r : ℝ) (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  ∫ u, if |z.2-u| ≤ r then G (z.1,u) else 0 ∂S.space

variable {G : ℝ × ℝ → ℝ} {r : ℝ}

theorem window_measurable (hm : Measurable G) : Measurable (S.window r G) := by
  let f := fun w : (ℝ × ℝ) × ℝ => if |w.1.2-w.2| ≤ r then G (w.1.1,w.2) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (hm.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_const
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem window_nonneg (hp : ∀ z, 0 ≤ G z) (z : ℝ × ℝ) : 0 ≤ S.window r G z :=
  integral_nonneg fun _ => ite_nonneg (hp _) le_rfl

theorem window_line {t : ℝ} (hr : 0 ≤ r) (hp : ∀ z, 0 ≤ G z)
    (hi : Integrable (fun u => G (t,u)) S.space) :
    Integrable (fun x => S.window r G (t,x)) S.space ∧
    (∫ x, S.window r G (t,x) ∂S.space) ≤ 2*r*(∫ u, G (t,u) ∂S.space) := by
  let f := fun w : ℝ × ℝ => if |w.1-w.2| ≤ r then G (t,w.2) else 0
  have hj : Integrable f (S.space.prod S.space) := by
    have hh : Integrable (fun w : ℝ × ℝ => G (t,w.2)) (S.space.prod S.space) := by
      simpa only [one_mul] using (integrable_const (μ := S.space) (1:ℝ)).mul_prod hi
    exact hh.indicator (s := {w : ℝ × ℝ | |w.1-w.2| ≤ r})
      (measurableSet_le (by fun_prop) measurable_const)
  refine ⟨hj.integral_prod_left,?_⟩
  change (∫ x, ∫ u, f (x,u) ∂S.space ∂S.space) ≤ _
  rw [← integral_prod f hj,integral_prod_symm f hj,← integral_const_mul]
  apply integral_mono_ae hj.integral_prod_right (hi.const_mul _)
  apply ae_of_all
  intro u
  have he : (fun x => f (x,u)) = (Icc (u-r) (u+r)).indicator (fun _ => G (t,u)) := by
    funext x
    have he : |x-u| ≤ r ↔ x ∈ Icc (u-r) (u+r) := by
      rw [abs_le,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    simp only [f,he,indicator]
  change (∫ x, f (x,u) ∂S.space) ≤ _
  rw [he,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
  have hs : S.space.real (Icc (u-r) (u+r)) ≤ volume.real (Icc (u-r) (u+r)) :=
    ENNReal.toReal_mono (by simp) (Measure.restrict_le_self _)
  rw [volume_real_Icc,show u+r-(u-r)=2*r by ring,max_eq_left (by positivity)] at hs
  exact mul_le_mul_of_nonneg_right hs (hp _)

theorem window_total (hr : 0 ≤ r) (hm : Measurable G) (hp : ∀ z, 0 ≤ G z)
    (hi : Integrable G S.area) :
    Integrable (S.window r G) S.area ∧
      (∫ z, S.window r G z ∂S.area) ≤ 2*r*(∫ z, G z ∂S.area) := by
  rw [area] at hi ⊢
  have hh := hi.prod_right_ae.mono fun t ht => S.window_line hr hp ht
  have hu := hi.integral_prod_left.const_mul (2*r)
  have hj : Integrable (S.window r G) (S.time.prod S.space) := by
    refine (integrable_prod_iff (S.window_measurable hm).aestronglyMeasurable).2
      ⟨hh.mono fun _ h => h.1,hu.mono' ?_ ?_⟩
    · exact (S.window_measurable hm).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hh] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [Real.norm_of_nonneg (S.window_nonneg hp _)]
    exact ht.2
  refine ⟨hj,?_⟩
  rw [integral_prod _ hj,integral_prod _ hi,← integral_const_mul]
  exact integral_mono_ae hj.integral_prod_left hu (hh.mono fun _ h => h.2)

end Strip

end
end LSV.Calibration.CIR
