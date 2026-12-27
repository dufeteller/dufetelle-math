/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RankDensity

/-!
# Identify the spacetime density and all positive-time joint laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

theorem joint_slice (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 D.T) :
    Integrable (Model.slice (F.density n) t) (D.model P).plane ∧
    (∫ w, Model.slice (F.density n) t w ∂(D.model P).plane) = 1 := by
  have hm := Model.slice_measurable (F.measurable n) t
  have he (x : ℝ) : (∫ y, Model.slice (F.density n) t (x,y) ∂(D.model P).factor) =
      F.q.q (t,x) := (F.marginal n ht x).2
  have hi : Integrable (Model.slice (F.density n) t) (D.model P).plane := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (F.marginal n ht x).1,?_⟩
    refine (F.q.integrable _ ht).congr (ae_of_all _ fun x => ?_)
    refine (he x).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (F.nonnegative n ((t,x),y))).symm)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [he]
  exact F.q.mass _ ht

theorem integrable_density (n : ℕ) :
    Integrable (F.density n) (D.model P).cylinder := by
  refine (Model.spatial_mass_bound (d := (D.model P)) (F.measurable n)
    (F.nonnegative n) (integrable_const 1) ?_).1
  filter_upwards [(D.model P).ae_clock] with t ht
  exact ⟨(F.joint_slice n ht).1,(F.joint_slice n ht).2.le⟩

theorem slice_law (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 D.T) :
    (F.law n t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw (F.density n) t := by
  let τ : D.Time := ⟨t,ht⟩
  let A := F.A n
  let v := F.dual n τ
  let u := A.fibre (D.temp F.m τ) v
  let f (z : ℝ × ℝ) := ENNReal.ofReal (F.q.q (t,z.1))
  let g (z : ℝ × ℝ) := ENNReal.ofReal (u z)
  have hq : Measurable (fun x => ENNReal.ofReal (F.q.q (t,x))) :=
    (F.q.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hf : Measurable f := hq.comp measurable_fst
  have hg : Measurable g := (A.fibre_measurable (D.temp F.m τ) v).ennreal_ofReal
  have hν : (F.Z.Q t : Measure ℝ).prod (D.model P).factor =
      (D.model P).plane.withDensity f := by
    rw [← F.q.law _ ht]
    exact prod_withDensity_left hq
  rw [law,dite_eq_left ht]
  change ((F.Z.Q t : Measure ℝ).prod (D.model P).factor).withDensity g = _
  rw [hν,← withDensity_mul _ hf hg,Model.sliceLaw]
  apply withDensity_congr_ae
  have hy : ∀ᵐ z ∂(D.model P).plane, 0 < z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0)))
  filter_upwards [hy] with z hz
  rw [Model.slice,F.density_eq n ht _ hz,ENNReal.ofReal_mul (F.q.positive _ ht _).le]
  rfl

end Sequence

end
end LSV.Calibration.CIR
