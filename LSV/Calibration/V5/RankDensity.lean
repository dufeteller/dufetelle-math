/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Extraction
import LSV.Calibration.V5.ScoredCoupling
import LSV.Interval.ScoreBudget

/-!
# Joint density on the physical cylinder and the exact law of every positive slice
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model)
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


/- Only the geometry (T, I) of scalarModel is used by the cylinder operations. -/
def atPrice (n : ℕ) := (F.J n).sample (F.m n)

def density (n : ℕ) := {z : Cylinder | z.1.1 ∈ Ioc 0 d.T}.indicator
  (fun z => Y.q.q z.1 * (F.A n).density (F.atPrice n z.1) z.2)

theorem atPrice_measurable (n : ℕ) : Measurable (F.atPrice n) :=
  (F.J n).sample_measurable _ (F.continuous n)

private theorem product_measurable {α : Type} [MeasurableSpace α] (T : ℝ)
    {q : ℝ × ℝ → ℝ} {a : ℝ × ℝ → α} {u : α → ℝ → ℝ}
    (hq : Measurable q) (ha : Measurable a)
    (hu : Measurable (fun z : α × ℝ => u z.1 z.2)) :
    Measurable ({z : Cylinder | z.1.1 ∈ Ioc 0 T}.indicator
      (fun z => q z.1 * u (a z.1) z.2)) := by
  have he : Measurable (fun z : Cylinder => z.1.1) := measurable_fst.comp measurable_fst
  have hi : MeasurableSet {z : Cylinder | z.1.1 ∈ Ioc 0 T} := he measurableSet_Ioc
  exact ((hq.comp measurable_fst).mul
    (hu.comp ((ha.comp measurable_fst).prodMk measurable_snd))).indicator hi

theorem measurable (n : ℕ) : Measurable (F.density n) :=
  product_measurable d.T (u := (F.A n).density) Y.q.measurable (F.atPrice_measurable n)
    (F.A n).density_measurable

theorem nonnegative (n : ℕ) (z : Cylinder) : 0 ≤ F.density n z := by
  apply indicator_nonneg
  intro w hw
  exact mul_nonneg (Y.q.positive _ hw _).le ((F.A n).density_pos _ _).le

theorem density_eq (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) (x y : ℝ) :
    F.density n ((t,x),y) =
      Y.q.q (t,x) * ((F.A n).atTime ⟨t,ht⟩ |>.problem (Z.Q t)).density
        ((F.J n).θ (⟨t,ht⟩,F.m n t)) (x,y) := by
  simp only [density,indicator,mem_ofPred_eq,ht,ite_true,Stage.density_eq,atPrice,Stage.Projection.sample,
    Stage.Projection.parameter,Data.date_of_mem ht]
  rfl

theorem marginal (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) (x : ℝ) :
    Integrable (fun y => F.density n ((t,x),y)) d.scalarModel.factor ∧
    (∫ y, F.density n ((t,x),y) ∂d.scalarModel.factor) = Y.q.q (t,x) := by
  obtain ⟨hi,he⟩ := ((F.A n).atTime ⟨t,ht⟩).conditional_mass (Z.Q t)
    ((F.J n).θ (⟨t,ht⟩,F.m n t)) x
  simp_rw [F.density_eq n ht]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  exact (congrArg (Y.q.q (t,x) * ·) he).trans (mul_one _)

theorem joint_slice (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    Integrable (Model.slice (F.density n) t) d.scalarModel.plane ∧
    (∫ w, Model.slice (F.density n) t w ∂d.scalarModel.plane) = 1 := by
  have hm := Model.slice_measurable (F.measurable n) t
  have he (x : ℝ) : (∫ y, Model.slice (F.density n) t (x,y) ∂d.scalarModel.factor) =
      Y.q.q (t,x) := (F.marginal n ht x).2
  have hi : Integrable (Model.slice (F.density n) t) d.scalarModel.plane := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (F.marginal n ht x).1,?_⟩
    refine (Y.q.integrable _ ht).congr (ae_of_all _ fun x => ?_)
    refine (he x).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (F.nonnegative n ((t,x),y))).symm)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [he]
  exact Y.q.mass _ ht

theorem integrable_density (n : ℕ) :
    Integrable (F.density n) d.scalarModel.cylinder := by
  refine (Model.spatial_mass_bound (d := d.scalarModel) (F.measurable n)
    (F.nonnegative n) (integrable_const 1) ?_).1
  filter_upwards [d.scalarModel.ae_clock] with t ht
  exact ⟨(F.joint_slice n ht).1,(F.joint_slice n ht).2.le⟩

theorem slice_law (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    (F.law n t : Measure (ℝ × ℝ)) = d.scalarModel.sliceLaw (F.density n) t := by
  let A := (F.A n).atTime ⟨t,ht⟩
  let v := (F.J n).θ (⟨t,ht⟩,F.m n t)
  let u := (A.problem (Z.Q t)).density v
  let f (z : ℝ × ℝ) := ENNReal.ofReal (Y.q.q (t,z.1))
  let g (z : ℝ × ℝ) := ENNReal.ofReal (u z)
  have hq : Measurable (fun x => ENNReal.ofReal (Y.q.q (t,x))) :=
    (Y.q.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hf : Measurable f := hq.comp measurable_fst
  have hg : Measurable g := (A.density_meas (Z.Q t) v).ennreal_ofReal
  have hν : (Z.Q t : Measure ℝ).prod d.scalarModel.factor =
      d.scalarModel.plane.withDensity f := by
    rw [← Y.q.law _ ht]
    exact prod_withDensity_left hq
  rw [law,dite_eq_left ht]
  change ((Z.Q t : Measure ℝ).prod d.scalarModel.factor).withDensity g = _
  rw [hν,← withDensity_mul _ hf hg,Model.sliceLaw]
  congr 1
  funext z
  rw [Model.slice,F.density_eq n ht,ENNReal.ofReal_mul (Y.q.positive _ ht _).le]
  rfl

end Sequence
end
end LSV.Calibration.V5
