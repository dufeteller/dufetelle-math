/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.DateKernel

/-!
# Conditional expectation at every fixed date and compatibility with the equation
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

open LSV.Interval (Profile UpperCut primitive plateauTest)

open LSV.Interval (cutoff cutoff_antitone primitive_bounds primitive_deriv)
open ProbabilityTheory LSV.Interval.Clock

namespace Solution
variable (S : Solution H B μ Q)

variable {t : ℝ}


theorem fixedMean_eq (ht : t ∈ Icc 0 d.T) (hi : S.FiniteAt t) :
    (fun x => S.fixedMean (t,x)) =ᵐ[S.states.fst t] fun x => S.raw (t,x) :=
  (S.raw_positive ht hi).mono fun _ hx => by simp [fixedMean,hx]

theorem fixedMean_integral (ht : t ∈ Icc 0 d.T) (hi : S.FiniteAt t)
    {A : Set ℝ} (ha : MeasurableSet A) :
    (∫ x in A, S.fixedMean (t,x) ∂S.states.fst t) =
      ∫ z in A ×ˢ univ, d.V (t,z) ∂S.states t := by
  rw [integral_congr_ae (ae_restrict_of_ae (S.fixedMean_eq ht hi))]
  exact ProbabilityTheory.setIntegral_condKernel_univ_right t ha
    (S.states_integrable hi).integrableOn

theorem fixedMean_conditional (ht : t ∈ Icc 0 d.T) (hi : S.FiniteAt t) :
    let m := (S.law : Measure (Paths d.T))
    let V := fun z => d.V (t,observe d t z)
    let M := fun z => S.fixedMean (t,(observe d t z).1)
    Integrable M m ∧
      M =ᵐ[m] m[V | MeasurableSpace.comap (fun z => (observe d t z).1) inferInstance] := by
  have ho : Measurable (observe d t) := ContinuousMap.measurable_eval _
  have hx : Measurable (fun z => (observe d t z).1) := ho.fst
  have hm : Measurable (fun x => S.fixedMean (t,x)) :=
    S.fixedMean_measurable.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (fun z => d.V (t,z)) := d.mV.comp (measurable_const.prodMk measurable_id)
  have hk := (S.raw_integrable hi).congr (S.fixedMean_eq ht hi).symm
  rw [S.states_price] at hk
  have hM := hk.comp_measurable hx
  refine ⟨hM,ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hi
    (fun _ _ _ => hM.integrableOn) ?_ ?_⟩
  · intro E hE _
    obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
    have he := S.fixedMean_integral ht hi hA
    rw [S.states_price,S.states_eq,setIntegral_map hA hm.aestronglyMeasurable hx.aemeasurable,
      setIntegral_map (hA.prod MeasurableSet.univ) hv.aestronglyMeasurable ho.aemeasurable] at he
    rw [show observe d t ⁻¹' (A ×ˢ univ) = (fun z => (observe d t z).1) ⁻¹' A by
      ext z; simp] at he
    exact he
  exact (hm.comp (comap_measurable (fun z => (observe d t z).1))).stronglyMeasurable.aestronglyMeasurable

theorem fixedMean_agrees (hc : S.Calibrated) :
    ∀ᵐ t ∂d.scalarModel.clock, ∀ᵐ x ∂(Q t : Measure ℝ),
      S.fixedMean (t,x) = d.physical S.p (t,x) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,hc.2.2.2] with t ht he
  change t ∈ Icc 0 d.T at ht
  have hu := ((S.fixedMean_conditional ht he.1).2.trans he.2.2.symm)
  have hp := S.projected (⟨t,ht⟩ : Icc (0:ℝ) d.T)
  have ho : observe d t = fun z => z ⟨t,ht⟩ := by
    have h : scalarTimeClamp d.T d.T_pos.le t = ⟨t,ht⟩ :=
      Subtype.ext (scalarTimeClamp_value _ _ _ ht)
    funext z;unfold observe;rw [h]
  change (S.law : Measure (Paths d.T)).map (fun z => (z ⟨t,ht⟩).1) = (Q t : Measure ℝ) at hp
  rw [← hp]
  apply (ae_map_iff (ContinuousMap.measurable_eval (⟨t,ht⟩ : Icc (0:ℝ) d.T)).fst.aemeasurable
    (measurableSet_eq_fun
      (S.fixedMean_measurable.comp (measurable_const.prodMk measurable_id))
      (hc.1.comp (measurable_const.prodMk measurable_id)))).mpr
  rw [ho] at hu
  exact hu

theorem observe_at (ht : t ∈ Icc 0 d.T) :
    observe d t = fun z => z ⟨t,ht⟩ := by
  have h : scalarTimeClamp d.T d.T_pos.le t = ⟨t,ht⟩ :=
    Subtype.ext (scalarTimeClamp_value _ _ _ ht)
  funext z;unfold observe;rw [h]

theorem finite_of_dominated (ht : t ∈ Icc 0 d.T) (hμ : P.Initial μ) {K : ℝ}
    (hd : ∀ x : ℝ, ∀ y ∈ d.I, d.V (t,x,y) ≤ K * P.U (t,y)) : S.FiniteAt t := by
  let r : Icc (0:ℝ) d.T := ⟨t,ht⟩
  have hm := (S.moment hμ r).1.const_mul K
  unfold FiniteAt
  have hv : Measurable (fun z => d.V (t,observe d t z)) := d.mV.comp (measurable_const.prodMk
    (show Measurable (observe d t) from ContinuousMap.measurable_eval _))
  refine hm.mono' hv.aestronglyMeasurable ?_
  filter_upwards [S.nonexit] with z hz
  change ‖d.V (t,observe d t z)‖ ≤ K*P.U (t,(z r).2)
  rw [observe_at ht,Real.norm_eq_abs,abs_of_pos (d.V_pos _ ht _ _ (hz r))]
  exact hd _ _ (hz r)

theorem initial_finite : S.FiniteAt 0 ↔
    Integrable (fun z => d.V (0,z)) (μ : Measure (ℝ × ℝ)) := by
  have ht := left_mem_Icc.mpr d.T_pos.le
  have hv : Measurable (fun z => d.V (0,z)) := d.mV.comp (measurable_const.prodMk measurable_id)
  rw [← S.initial, integrable_map_measure hv.aestronglyMeasurable
    (ContinuousMap.measurable_eval _).aemeasurable,FiniteAt,observe_at ht]
  rfl

end Solution
end
end LSV.Calibration.V5
