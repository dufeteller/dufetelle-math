/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Cost
import LSV.ContinuousDensityProbability

/-!
# Conditional Gibbs laws as probability measures on the plane
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 240000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ)

def fibre (z : ℝ × ℝ) := (A.slice (t,v,z.1)).u z.2

theorem fibre_measurable : Measurable (A.fibre t v) := by
  have hz : Measurable (fun z : ℝ × ℝ => ((t,v,z.1),z.2)) := by fun_prop
  have h := A.u_measurable.comp hz
  simp only [Function.comp_def] at h
  unfold fibre
  exact h

abbrev base (Q : ProbabilityMeasure ℝ) := (Q : Measure ℝ).prod ray

theorem fibre_nonneg : 0 ≤ᵐ[base Q] A.fibre t v := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (Q : Measure ℝ))).ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0)))] with z hz
  exact ((A.slice _).u_pos hz).le

theorem fibre_total : Integrable (A.fibre t v) (base Q) ∧
    (∫ z, A.fibre t v z ∂base Q) = 1 := by
  have hi : Integrable (A.fibre t v) (base Q) := by
    refine (integrable_prod_iff (A.fibre_measurable t v).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (A.slice (t,v,x)).integrable,?_⟩
    refine (integrable_const (1:ℝ)).congr (ae_of_all _ fun x => ?_)
    rw [← (A.slice (t,v,x)).probability]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (Real.norm_of_nonneg ((A.slice (t,v,x)).u_pos hy).le).symm
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [fibre,Slice.probability,integral_const,probReal_univ,one_smul]

def joint : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨_,withDensity_probability _ _ (A.fibre_total Q t v).1 (A.fibre_nonneg Q t v)
    (A.fibre_total Q t v).2⟩

theorem joint_positive : ∀ᵐ z ∂(A.joint Q t v : Measure (ℝ × ℝ)), 0 < z.2 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (Measure.quasiMeasurePreserving_snd (μ := (Q : Measure ℝ))).ae
    (ae_restrict_mem measurableSet_Ioi)

theorem joint_integrable (f : ℝ × ℝ → ℝ) :
    Integrable f (A.joint Q t v : Measure (ℝ × ℝ)) ↔
      Integrable (fun z => A.fibre t v z*f z) (base Q) := by
  have hm := (A.fibre_measurable t v).aemeasurable (μ := base Q)
  change Integrable f ((base Q).withDensity (fun z => ENNReal.ofReal (A.fibre t v z))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [A.fibre_nonneg Q t v] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

theorem joint_integral {f : ℝ × ℝ → ℝ}
    (hi : Integrable f (A.joint Q t v : Measure (ℝ × ℝ))) :
    (∫ z, f z ∂(A.joint Q t v : Measure (ℝ × ℝ))) =
      ∫ x, ∫ y, (A.slice (t,v,x)).u y*f (x,y) ∂ray ∂(Q : Measure ℝ) :=
  (integral_withDensity_ofReal _ _ (A.fibre_measurable t v).aemeasurable
    (A.fibre_nonneg Q t v) f).trans (integral_prod _ ((A.joint_integrable Q t v f).mp hi))

theorem joint_fst : (A.joint Q t v).map Prod.fst = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map_of_stronglyMeasurable measurable_fst f.continuous.stronglyMeasurable]
  have hi : Integrable (fun z => f z.1) (A.joint Q t v : Measure (ℝ × ℝ)) :=
    (f.compContinuous (⟨Prod.fst,continuous_fst⟩ : C(ℝ × ℝ,ℝ))).integrable _
  rw [A.joint_integral Q t v hi]
  simp only [integral_mul_const,Slice.probability,one_mul]

theorem joint_moment (i : ι) :
    (∫ z, A.test i z ∂(A.joint Q t v : Measure (ℝ × ℝ))) = A.raw Q t v i :=
  A.joint_integral Q t v (f := A.test i) ((boundedTest (A.test i)).integrable _)

end Stage

end
end LSV.Calibration.CIR
