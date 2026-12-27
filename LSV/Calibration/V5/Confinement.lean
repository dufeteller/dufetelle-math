/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.StrongDensity
import LSV.Calibration.V5.Conditioning

/-!
# Uniform confinement on the cylinder and identification of a positive Borel limit
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


def confinement (n : ℕ) (z : Cylinder) := |weightR P z| * F.density n z

theorem confinement_nonneg (n : ℕ) (z : Cylinder) : 0 ≤ F.confinement n z :=
  mul_nonneg (abs_nonneg _) (F.nonnegative n z)

theorem confinement_measurable (n : ℕ) : Measurable (F.confinement n) :=
  ((P.mR.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).norm).mul
    (F.measurable n)

theorem confinement_slice (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
    Integrable (Model.slice (F.confinement n) t) d.scalarModel.plane ∧
      d.scalarModel.spatialMass (F.confinement n) t ≤ F.spend n t := by
  let s : Ioc (0:ℝ) d.T := ⟨t,ht⟩
  let v := (F.J n).θ (s,F.m n t)
  let A := (F.A n).atTime s
  let u := Model.slice (F.confinement n) t
  let f (x : ℝ) := A.mean (Potential.lift P.R) (A.input v x)
  have he (x : ℝ) : Integrable (fun y => u (x,y)) d.scalarModel.factor ∧
      (∫ y, u (x,y) ∂d.scalarModel.factor) = Y.q.q (t,x)*f x := by
    have hu : (fun y => u (x,y)) =ᵐ[d.scalarModel.factor] fun y =>
        Y.q.q (t,x) * (A.u v x y * P.R (t,y)) := by
      filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
      have hp := zero_le_one.trans (P.R_one (w := (t,x,y)) ⟨Ioc_subset_Icc_self ht,hy⟩)
      simp only [u,Model.slice,confinement,weightR,abs_of_nonneg hp,F.density_eq n ht,
        Stage.density_eq]
      change P.R (t,y) * (Y.q.q (t,x) * A.u v x y) = _
      ring
    refine ⟨Integrable.congr ((A.mean_integrable (F.scale n) P.growth.1
      (A.input v x)).const_mul _) hu.symm,?_⟩
    rw [integral_congr_ae hu,integral_const_mul]
    rfl
  have hm := Model.slice_measurable (F.confinement_measurable n) t
  have hq : Measurable (fun x => Y.q.q (t,x)) :=
    Y.q.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable f (Z.Q t : Measure ℝ) :=
    (A.regular_mean (F.scale n) P.growth.1).integrable s v _
  rw [← Y.q.law t ht,integrable_withDensity_iff_integrable_smul₀'
    hq.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [ENNReal.toReal_ofReal (Y.q.positive _ ht _).le,smul_eq_mul] at hi
  have hj : Integrable u d.scalarModel.plane := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (he x).1,?_⟩
    refine hi.congr (ae_of_all _ fun x => (he x).2.symm.trans ?_)
    exact integral_congr_ae (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (F.confinement_nonneg n ((t,x),y))).symm)
  refine ⟨hj,?_⟩
  have hp : d.scalarModel.spatialMass (F.confinement n) t = A.budget v (Z.Q t) P.R := by
    change (∫ w, u w ∂d.scalarModel.plane) = ∫ x, f x ∂(Z.Q t : Measure ℝ)
    rw [← Y.q.law _ ht,integral_withDensity_ofReal _ _ hq.aemeasurable
      (ae_of_all _ fun x => (Y.q.positive _ ht x).le),integral_prod _ hj]
    exact integral_congr_ae (ae_of_all _ fun x => (he x).2)
  rw [hp,spend,Stage.Projection.spent,dite_eq_left ht]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ t^2/8)
    (integral_nonneg fun x => A.dissipation_nonneg (tests φ n) (A.input v x)))

theorem confinement_budget (n : ℕ) :
    Integrable (fun z => weightR P z * F.density n z) d.scalarModel.cylinder ∧
      (∫ z, weightR P z * F.density n z ∂d.scalarModel.cylinder) ≤ F.limitBound := by
  have he : d.scalarModel.clock = volume.restrict (Ioc 0 d.T) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  obtain ⟨hi,hb⟩ := F.total_spend n
  unfold IntegrableOn at hi
  rw [← he] at hi hb
  obtain ⟨hu,hv⟩ := Model.spatial_mass_bound (F.confinement_measurable n)
    (F.confinement_nonneg n) hi (d.scalarModel.ae_clock.mono fun _ ht => F.confinement_slice n ht)
  have hh : F.confinement n =ᵐ[d.scalarModel.cylinder] fun z => weightR P z * F.density n z := by
    filter_upwards [d.scalarModel.ae_domain] with z hz
    have hp : 0 ≤ weightR P z := zero_le_one.trans (P.R_one (w := Interval.point z) hz)
    exact congrArg (· * F.density n z) (abs_of_nonneg hp)
  exact ⟨hu.congr hh,(integral_congr_ae hh).symm.trans_le (hv.trans hb)⟩

theorem density_limit (σ : ℕ → ℕ) (p : Cylinder → ℝ)
    (hi : Integrable p d.scalarModel.cylinder)
    (hs : Tendsto (fun n => ∫ z, |F.density (σ n) z - p z| ∂d.scalarModel.cylinder) atTop (𝓝 0)) :
    DensityLimit P (fun n => F.density (σ n)) p :=
  ⟨⟨hi,fun _ => F.integrable_density _,hs⟩,
    fun _ => ae_of_all _ (F.nonnegative _),F.limitBound,fun _ => F.confinement_budget _⟩

theorem borel_limit {σ : ℕ → ℕ} {p : Cylinder → ℝ}
    (h : DensityLimit P (fun n => F.density (σ n)) p) :
    ∃ g : Cylinder → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧
      DensityLimit P (fun n => F.density (σ n)) g := by
  let f := h.strong.1.1.mk p
  let g (z) := |f z|
  have hg : p =ᵐ[d.scalarModel.cylinder] g := by
    filter_upwards [h.strong.1.1.ae_eq_mk,h.limit_nonnegative] with z hz hp
    exact (abs_of_nonneg hp).symm.trans (congrArg abs hz)
  refine ⟨g,h.strong.1.1.stronglyMeasurable_mk.measurable.norm,fun z => abs_nonneg _,
    F.density_limit σ g (h.strong.1.congr hg) (h.strong.2.2.congr' ?_)⟩
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [hg] with z hz
  simp only [hz]

end Sequence
end
end LSV.Calibration.V5
