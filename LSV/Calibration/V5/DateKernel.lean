/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Kernel.Disintegration.Integral
import LSV.Calibration.V5.DiscountedMoment

/-!
# One Borel conditional variance for all integrable dates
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


def states : Kernel ℝ (ℝ × ℝ) :=
  (Kernel.id.prod (Kernel.const ℝ (S.law : Measure (Paths d.T)))).map
    (fun z => (Equation.PathLaw.sample d z).2)

instance : IsFiniteKernel S.states := by
  unfold states
  infer_instance

theorem states_eq (t : ℝ) : S.states t = (S.law : Measure _).map (observe d t) := by
  rw [states, Kernel.map_apply _ (Equation.PathLaw.sample_measurable d).snd,
    Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map (Equation.PathLaw.sample_measurable d).snd (show Measurable (Prod.mk t : Paths d.T → _) by fun_prop)]
  rfl

theorem states_price (t : ℝ) : S.states.fst t =
    (S.law : Measure (Paths d.T)).map (fun z => (observe d t z).1) := by
  rw [Kernel.fst_apply,S.states_eq,Measure.map_map measurable_fst
    (show Measurable (observe d t) from ContinuousMap.measurable_eval _)]
  rfl

def raw (w : ℝ × ℝ) := ∫ y, d.V (w.1,w.2,y) ∂S.states.condKernel w

theorem raw_measurable : Measurable S.raw := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => d.V (z.1.1,z.1.2,z.2)) :=
    d.mV.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := S.states.condKernel)).measurable

def fixedMean (w : ℝ × ℝ) := if 0 < S.raw w then S.raw w else 1

theorem fixedMean_measurable : Measurable S.fixedMean :=
  Measurable.ite (measurableSet_lt measurable_const S.raw_measurable)
    S.raw_measurable measurable_const

theorem fixedMean_pos (w : ℝ × ℝ) : 0 < S.fixedMean w := by
  unfold fixedMean
  split <;> first | assumption | exact one_pos

def FiniteAt (t : ℝ) : Prop :=
  Integrable (fun z => d.V (t,observe d t z)) (S.law : Measure _)

theorem states_integrable (hi : S.FiniteAt t) : Integrable (fun z => d.V (t,z)) (S.states t) := by
  rw [S.states_eq,integrable_map_measure
    (show Measurable (fun z => d.V (t,z)) by have := d.mV; fun_prop).aestronglyMeasurable
      (show Measurable (observe d t) from ContinuousMap.measurable_eval _).aemeasurable]
  exact hi

theorem raw_integrable (hi : S.FiniteAt t) :
    Integrable (fun x => S.raw (t,x)) (S.states.fst t) := by
  have hu := S.states_integrable hi
  rw [← S.states.disintegrate S.states.condKernel] at hu
  exact hu.integral_compProd

theorem raw_positive (ht : t ∈ Icc 0 d.T) (hi : S.FiniteAt t) :
    ∀ᵐ x ∂S.states.fst t, 0 < S.raw (t,x) := by
  have hu := S.states_integrable hi
  have hp : ∀ᵐ z ∂S.states t, 0 < d.V (t,z) := by
    rw [S.states_eq]
    exact (ae_map_iff (show Measurable (observe d t) from ContinuousMap.measurable_eval _).aemeasurable
      (measurableSet_lt measurable_const (d.mV.comp (measurable_const.prodMk measurable_id)))).mpr
      (S.nonexit.mono fun z hz => d.V_pos t ht _ _ (hz _))
  rw [← S.states.disintegrate S.states.condKernel] at hu hp
  filter_upwards [hu.ae_of_compProd,Kernel.ae_ae_of_ae_compProd hp] with x hx h
  have hv := integral_nonneg_of_ae (h.mono fun _ hy => hy.le)
  refine lt_of_le_of_ne hv (fun he => ?_)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ hy => hy.le) hx).mp he.symm
  obtain ⟨y,hy,hy'⟩ := (h.and hz).exists
  exact hy.ne' hy'

end Solution

end
end LSV.Calibration.V5
