/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Physical
import LSV.Interval.ChangedCurve

/-!
# A common time change for all four coefficients of the V5 curve
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

namespace Data
variable (d : Data) (p : Cylinder → ℝ)

def entries : Fin 4 → Point → ℝ :=
  ![d.variance p,d.covariance p,fun w => d.eta w^2,d.b]

def budget (w : Point) := ∑ i, ‖d.entries p i w‖

theorem entry_bound (i : Fin 4) (w : Point) : ‖d.entries p i w‖ ≤ d.budget p w :=
  Finset.single_le_sum (f := fun j => ‖d.entries p j w‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

theorem entries_measurable (hp : Measurable p) (i : Fin 4) :
    Measurable (d.entries p i) := by
  have hv := (d.measurable_effective hp).comp measurable_cylinderPoint
  fin_cases i
  · exact hv
  · exact (d.mrho.mul d.meta').mul hv.sqrt
  · exact d.meta'.pow_const (2 : ℕ)
  · exact d.mb

end Data

theorem Equation.entries (h : Equation H B μ Q p C) (i : Fin 4) :
    Integrable (d.entries p i) (d.scalarModel.occupation p) := by
  obtain ⟨_,hl⟩ := h.limit
  obtain ⟨hv,hb,he,hc⟩ := hl.characteristics B H h.measurable h.nonnegative
  fin_cases i
  · exact hv
  · exact hc
  · exact he
  · exact hb

theorem Equation.coefficient_clock (h : Equation H B μ Q p C) :
    ∃ c : Clock, ∀ᵐ t ∂d.scalarModel.clock, ∀ i : Fin 4,
      Integrable (fun z => d.entries p i (t,z)) (C t : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖d.entries p i (t,z)‖ ∂(C t : Measure (ℝ × ℝ))) ≤ c.speed t := by
  have hm : Measurable (d.budget p) :=
    Finset.measurable_fun_sum _ fun i _ => (d.entries_measurable p h.measurable i).norm
  have hi : Integrable (d.budget p) (d.scalarModel.occupation p) :=
    integrable_finsetSum _ fun i _ => (h.entries i).norm
  obtain ⟨hs,hg,_⟩ := d.scalarModel.disintegrate h.measurable h.nonnegative h.slices hm hi
  let G := (Icc 0 d.T).indicator (sliceAverage C (d.budget p))
  have hG : Integrable G volume := hg.integrable_indicator measurableSet_Icc
  have ha := hG.aestronglyMeasurable
  let c : Clock := ⟨fun t => |ha.mk G t|,ha.measurable_mk.norm,
    (hG.congr ha.ae_eq_mk).abs,fun _ => abs_nonneg _⟩
  refine ⟨c,?_⟩
  filter_upwards [hs,ae_restrict_of_ae ha.ae_eq_mk,ae_restrict_mem measurableSet_Icc]
    with t ht he ht'
  intro i
  have hj : Integrable (fun z => d.entries p i (t,z)) (C t : Measure (ℝ × ℝ)) :=
    ht.mono' ((d.entries_measurable p h.measurable i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z => d.entry_bound p i (t,z))
  refine ⟨hj,(integral_mono hj.norm ht (fun z => d.entry_bound p i (t,z))).trans ?_⟩
  change sliceAverage C (d.budget p) t ≤ 1 + |ha.mk G t|
  rw [← he,show G t = _ from indicator_of_mem ht' _]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

namespace Equation
variable (h : Equation H B μ Q p C) (c : Clock)

def changed (h : Equation H B μ Q p C) (c : Clock) :
    LinearCurve (c.change_pos d.T_pos) μ where
  law s := C (projIcc 0 d.T d.T_pos.le (c.change.symm s))
  continuous := h.continuous.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc.comp c.change.symm.continuous))
    (fun s => (projIcc 0 d.T d.T_pos.le (c.change.symm s)).property)
  initial := by
    rw [c.inverse_zero,projIcc_of_mem d.T_pos.le (left_mem_Icc.mpr d.T_pos.le)]
    exact h.start
  density w := d.scalarModel.extended p (c.change.symm w.1,w.2)
  measurable := (d.scalarModel.extended_measurable h.measurable).comp
    ((c.change.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  nonnegative w := d.scalarModel.extended_nonnegative h.nonnegative _
  density_slices := by
    have hh := c.transfer_ae (T := d.T) h.slices
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with s hs ht
    rw [projIcc_of_mem _ (c.back ht),hs,d.scalarModel.sliceLaw_extended]
  A := c.field (d.variance p)
  M := c.field (d.covariance p)
  E := c.field (fun w => d.eta w^2)
  drift := c.field d.b

theorem changed_law {s : ℝ} (hs : s ∈ Icc 0 (c.change d.T)) :
    (h.changed c).law s = C (c.change.symm s) := by
  change C (projIcc _ _ _ (c.change.symm s)) = _
  rw [projIcc_of_mem _ (c.back hs)]

theorem changed_entry (i : Fin 4) :
    (h.changed c).generatorCoefficientVector i = c.field (d.entries p i) := by
  fin_cases i <;> rfl

theorem changed_norm
    (hh : ∀ᵐ t ∂d.scalarModel.clock, ∀ i : Fin 4,
      Integrable (fun z => d.entries p i (t,z)) (C t : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖d.entries p i (t,z)‖ ∂(C t : Measure (ℝ × ℝ))) ≤ c.speed t) :
    ∀ᵐ s ∂compactTimeMeasure (c.change d.T), ∀ i,
      Integrable (fun z => (h.changed c).generatorCoefficientVector i (s,z))
        ((h.changed c).law s : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖(h.changed c).generatorCoefficientVector i (s,z)‖
        ∂((h.changed c).law s : Measure (ℝ × ℝ))) ≤ 1 := by
  filter_upwards [c.transfer_ae (T := d.T) hh,ae_restrict_mem measurableSet_Icc] with s hs ht
  intro i
  rw [h.changed_law c ht,h.changed_entry]
  exact c.normalized (hs i).1 (hs i).2

theorem changed_covariance :
    ∀ᵐ s ∂compactTimeMeasure (c.change d.T), ∀ᵐ z ∂((h.changed c).law s : Measure (ℝ × ℝ)),
      ∀ u v : ℝ, 0 ≤ (h.changed c).A (s,z)*u^2 + 2*(h.changed c).M (s,z)*u*v +
        (h.changed c).E (s,z)*v^2 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [h.changed_law c hs]
  have ht := c.back hs
  filter_upwards [h.lives _] with z hz
  let w : Point := (c.change.symm s,z)
  have he : 0 < d.variance p w :=
    d.effective_positive H p (z := cylinderPoint w) ⟨ht,hz⟩
  have hr : |d.rho w| ≤ 1 := (d.correlation _ ht z.1 _ hz).le
  have hr' : 0 ≤ 1 - d.rho w ^ 2 := by nlinarith [sq_abs (d.rho w),abs_nonneg (d.rho w)]
  intro u v
  let r := c.speed (c.change.symm s)
  change 0 ≤ d.variance p w / r * u^2 + 2 * (d.covariance p w / r) * u * v +
    d.eta w^2 / r * v^2
  have hp : 0 < r := c.speed_pos _
  have hx : 0 ≤ ((sqrt (d.variance p w)*u + d.rho w*d.eta w*v)^2 +
    (1-d.rho w^2)*(d.eta w*v)^2)/r := by positivity
  apply hx.trans_eq
  unfold Data.covariance
  field_simp
  linear_combination u^2 * Real.sq_sqrt he.le

end Equation
end
end LSV.Calibration.V5
