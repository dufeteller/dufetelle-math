/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungBorel

/-!
# The graph in (38) and a measurable choice on exceptional fibres
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

namespace Step
variable (V : Step D P μ n)


open Rigidity (tilt Admissible)

def sectionLaw (z : ℝ × ℝ) := tilt ray (fun y => V.h.conditional (z,y))

theorem sectionLaw_meas : Measurable V.sectionLaw := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  have he : (fun z => V.sectionLaw z E) =
      fun z => ∫⁻ y, ENNReal.ofReal (V.h.conditional (z,y)) ∂ray.restrict E := by
    funext z
    exact withDensity_apply _ hE
  rw [he]
  exact V.h.conditional_measurable.ennreal_ofReal.lintegral_prod_right'

theorem sectionLaw_prop {z : ℝ × ℝ} (hz : V.h.Fibre z) :
    IsProbabilityMeasure (V.sectionLaw z) ∧ Rigidity.Lives (V.sectionLaw z) ∧
    Integrable id (V.sectionLaw z) ∧ V.M z = ∫ y, y ∂V.sectionLaw z := by
  have hm : Measurable (fun y => V.h.conditional (z,y)) := V.h.conditional_measurable.comp
    (measurable_const (a := z) |>.prodMk (measurable_id (α := ℝ)))
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · rw [sectionLaw,tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hz.density (ae_of_all _ hz.nonnegative),
      hz.mass,ENNReal.ofReal_one]
  · exact (withDensity_absolutelyContinuous _ _).ae_le
      (show ∀ᵐ y ∂ray, 0 < y from ae_restrict_mem measurableSet_Ioi)
  · apply (Rigidity.tilt_int hm hz.nonnegative).mpr
    exact hz.moment.congr (ae_of_all _ fun _ => mul_comm ..)
  · rw [sectionLaw,Rigidity.tilt_integral hm hz.nonnegative]
    exact hz.average.symm.trans (integral_congr_ae (ae_of_all _ fun _ => mul_comm ..))

theorem exists_field :
    ∃ f : ℝ × ℝ → Rigidity.State, Measurable f ∧ (∀ z, Admissible (f z)) ∧
      ∀ᵐ z ∂base D P μ, (f z).1.toMeasure = V.sectionLaw z ∧ (f z).2 = V.M z := by
  classical
  have hf : ∀ᵐ z ∂base D P μ, V.h.Fibre z := by
    rw [← V.prices]
    exact V.F.prices_ac.ae_le V.h.fibres
  obtain ⟨N,hn,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hf)
  have hg (z) (h : z ∉ N) : V.h.Fibre z := by_contra fun h' => h (hn h')
  let K := fun z => if z ∈ N then Measure.dirac (1:ℝ) else V.sectionLaw z
  let m := fun z => if z ∈ N then (1:ℝ) else V.M z
  have hk (z) : IsProbabilityMeasure (K z) := by
    unfold K
    split
    · infer_instance
    exact (V.sectionLaw_prop (hg z (by assumption))).1
  have hk' : Measurable K := measurable_const.ite hm V.sectionLaw_meas
  have hm' : Measurable m := measurable_const.ite hm V.M_meas
  refine ⟨fun z => (⟨K z,hk z⟩,m z),?_,?_,?_⟩
  · have hh : Measurable (fun z => (⟨K z,hk z⟩ : ProbabilityMeasure ℝ)) :=
      hk'.subtype_mk
    exact hh.prodMk hm'
  · intro z
    change Rigidity.Lives (K z) ∧ Integrable id (K z) ∧ m z = ∫ y, y ∂K z
    by_cases h : z ∈ N
    · simp [K,m,h,Rigidity.Lives,integrable_dirac]
    simp only [K,m,ite_eq_right h]
    exact (V.sectionLaw_prop (hg z h)).2
  filter_upwards [show ∀ᵐ z ∂base D P μ, z ∉ N by simpa [ae_iff] using hz] with z h
  exact ⟨ite_eq_right h,ite_eq_right h⟩

end Step

end FirstMoment

end
end LSV.Calibration.CIR
