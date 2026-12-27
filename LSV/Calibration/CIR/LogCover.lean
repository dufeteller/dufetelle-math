/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogWindow

/-!
# Four cells control a weighted local average independently of the density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}


def Control (f : ℝ → ℝ) (r K : ℝ) :=
  ∀ y, IntegrableOn f (ball r y) ∧ localMass f r y ≤ K

theorem double (hr : 0 < r) (h : Control f (r/2) K) : Control f r (K+K) := by
  intro y
  have ha := h (y-r/2)
  have hb := h (y+r/2)
  simp only [localMass,ball,show y-r/2-r/2=y-r by ring,sub_add_cancel,add_sub_cancel_right,
    show y+r/2+r/2=y+r by ring] at ha hb
  have h₁ : y-r ≤ y := by linarith
  have h₂ : y ≤ y+r := by linarith
  constructor
  · have hi := ha.1.union hb.1
    rwa [Icc_union_Icc_eq_Icc h₁ h₂] at hi
  rw [localMass,ball,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (h₁.trans h₂),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h₁).mpr ha.1)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr hb.1),
    intervalIntegral.integral_of_le h₁,intervalIntegral.integral_of_le h₂,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  exact add_le_add ha.2 hb.2

theorem four_cells (hr : 0 < r) (hq : Continuous q) (hp : ∀ x, 0 < q x) :
    Control (densityRatio q r) r 4 := by
  have hh : Control (densityRatio q r) (r/4) 1 := cell_cost hr hq hp
  rw [show r/4=r/2/2 by ring] at hh
  simpa only [show (1:ℝ)+1+(1+1)=4 by norm_num] using double hr (double (half_pos hr) hh)

theorem weighted (hr : 0 < r) (hq : Continuous q) (hp : ∀ x, 0 < q x)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f) :
    Integrable (fun x => densityRatio q r x * localMass f r x) ∧
    (∫ x, densityRatio q r x * localMass f r x) ≤ 4*(∫ x, f x) := by
  let g := densityRatio q r
  let G := fun z : ℝ × ℝ => g z.1 * (if |z.2-z.1| ≤ r then f z.2 else 0)
  have hm : Measurable g := hq.measurable.div (local_meas hq.measurable _)
  have hg : Measurable G := (hm.comp measurable_fst).mul
    (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (hf.comp measurable_snd) measurable_const)
  have he (y : ℝ) : (fun x => G (x,y)) = (ball r y).indicator (fun x => g x * f y) := by
    funext x
    simp only [G,indicator,mem_ball,abs_sub_comm y x]
    split <;> simp
  have h₀ (x y : ℝ) : 0 ≤ G (x,y) :=
    mul_nonneg (densityRatio_pos hr hq hp _).le (ite_nonneg (hn _) le_rfl)
  have hc := four_cells hr hq hp
  have hu (y : ℝ) : (∫ x, ‖G (x,y)‖) ≤ 4*f y := by
    simp_rw [Real.norm_of_nonneg (h₀ _ y)]
    rw [he,integral_indicator (show MeasurableSet (ball r y) from measurableSet_Icc),
      integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hc y).2 (hn y)
  have hj : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun y => by
        rw [he]
        exact IntegrableOn.integrable_indicator ((hc y).1.mul_const _) measurableSet_Icc
    apply (hi.const_mul 4).mono_nonneg hg.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · exact ae_of_all _ fun _ => integral_nonneg (fun _ => norm_nonneg _)
    exact ae_of_all _ hu
  have hv : (fun x => g x * localMass f r x) = fun x => ∫ y, G (x,y) := by
    funext x
    rw [local_eq,← integral_const_mul]
  change Integrable (fun x => g x * localMass f r x) ∧
    (∫ x, g x * localMass f r x) ≤ _
  rw [hv]
  refine ⟨hj.integral_prod_left,?_⟩
  rw [← integral_prod G hj,integral_prod_symm G hj,← integral_const_mul]
  exact integral_mono hj.integral_prod_right (hi.const_mul _) fun y =>
    (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hu y))

end LogApprox
end
end LSV.Calibration.CIR
