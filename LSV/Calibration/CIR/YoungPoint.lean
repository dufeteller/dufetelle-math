/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CenteredIdentity

/-!
# A Borel representative of the limiting law and its conditional mean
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

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}

open Tensor (Regular)
open Compensation (Site times past)
open FirstMoment.Projection (v reaction reaction_regular)
variable {u : ℝ → ℝ} {a : ℝ}

variable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))


theorem exists_point (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ k : Site → Sample, Measurable k ∧ (∀ z, Rigidity.Admissible (k z).state) ∧
      ∀ᵐ z ∂base D P μ, L.Y z = Measure.dirac (k z) ∧ draw (k z) = L.barycentre z ∧
        (k z).mean = (∫ y, y ∂L.barycentre z) ∧ sizeBiased (k z) = L.tilted z := by
  classical
  obtain ⟨N,hn,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (L.concentration hi))
  let K := fun z => if z ∈ N then Measure.dirac (1 : ℝ) else L.barycentre z
  let m := fun z => if z ∈ N then (1:ℝ) else ∫ y, y ∂L.barycentre z
  have hk (z) : IsProbabilityMeasure (K z) := by
    unfold K
    split <;> infer_instance
  have mk : Measurable K := measurable_const.ite hm L.barycentre.measurable
  have mm : Measurable m := measurable_const.ite hm
    measurable_id.stronglyMeasurable.integral_kernel.measurable
  let s : Site → Rigidity.State := fun z => (⟨K z,hk z⟩,m z)
  have ms : Measurable s := mk.subtype_mk.prodMk mm
  have he (z) (h : z ∉ N) : ∃ a : Sample, Rigidity.Admissible a.state ∧
      L.Y z = Measure.dirac a ∧ draw a = L.barycentre z ∧ a.mean = (∫ y, y ∂L.barycentre z) ∧
      sizeBiased a = L.tilted z ∧ s z = a.state := by
    obtain ⟨a,ha,hy,hd,hq,ht⟩ := (show ∃ a : Sample, Rigidity.Admissible a.state ∧
      L.Y z = Measure.dirac a ∧ draw a = L.barycentre z ∧ a.mean = (∫ y, y ∂L.barycentre z) ∧
      sizeBiased a = L.tilted z from by_contra fun h' => h (hn h'))
    refine ⟨a,ha,hy,hd,hq,ht,Prod.ext (ProbabilityMeasure.toMeasure_injective ?_) ?_⟩
    · exact (ite_eq_right h).trans hd.symm
    · exact (ite_eq_right h).trans hq.symm
  have hs (z) : Rigidity.Admissible (s z) := by
    by_cases h : z ∈ N
    · change Rigidity.Lives (K z) ∧ Integrable id (K z) ∧ m z = ∫ y, y ∂K z
      simp [K,m,h,Rigidity.Lives,integrable_dirac]
    obtain ⟨a,ha,_,_,_,_,heq⟩ := he z h
    exact heq.symm ▸ ha
  let k := fun z => sampleOf (s z) (hs z)
  refine ⟨k,Sample.lift_measurable ms,hs,?_⟩
  filter_upwards [show ∀ᵐ z ∂base D P μ, z ∉ N by simpa [ae_iff] using hz] with z h
  obtain ⟨a,_,hy,hd,hq,ht,heq⟩ := he z h
  rw [show k z = a from Sample.injective heq]
  exact ⟨hy,hd,hq,ht⟩

def point := (L.exists_point hi).choose
theorem point_meas : Measurable (L.point hi) := (L.exists_point hi).choose_spec.1
theorem point_valid (z : Site) : Rigidity.Admissible (L.point hi z).state :=
  (L.exists_point hi).choose_spec.2.1 z

theorem point_ae : ∀ᵐ z ∂base D P μ, L.Y z = Measure.dirac (L.point hi z) ∧
    draw (L.point hi z) = L.barycentre z ∧ (L.point hi z).mean = (∫ y, y ∂L.barycentre z) ∧
    sizeBiased (L.point hi z) = L.tilted z := (L.exists_point hi).choose_spec.2.2

theorem point_test (g : BoundedContinuousFunction Sample ℝ) (hw : Integrable w (base D P μ)) :
    Tendsto (fun n => ∫ z, w z*g (L.observation n z) ∂base D P μ) atTop
      (𝓝 (∫ z, w z*g (L.point hi z) ∂base D P μ)) := by
  convert L.weighted g w hw using 2
  apply integral_congr_ae
  filter_upwards [L.point_ae hi] with z hz
  rw [average,hz.1,integral_dirac]

end Young

end FirstMoment

end
end LSV.Calibration.CIR
