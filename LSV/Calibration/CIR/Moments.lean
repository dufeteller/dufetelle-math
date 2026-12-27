/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Tangent
import LSV.Interval.MomentInverse

/-!
# Integrated conditional moments and supporting inequality under a prescribed price law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open LSV.Interval (corrected corrected_surjective MomentMonotone)
variable (Q : ProbabilityMeasure ℝ) (t : Ioi (0:ℝ))

def B (i : ι) := ‖boundedTest (A.test i)‖

def raw (v : ι → ℝ) (i : ι) :=
  ∫ x, A.mean (boundedTest (A.test i)) (t,v,x) ∂(Q : Measure ℝ)

def Z (v : ι → ℝ) := ∫ x, (A.slice (t,v,x)).psi ∂(Q : Measure ℝ)

theorem psi_integrable (v : ι → ℝ) : Integrable (fun x => (A.slice (t,v,x)).psi) (Q : Measure ℝ) :=
  (integrable_const _).mono'
    (A.continuous_psi.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun x => A.psi_bound t v x)

theorem feature_continuous (i : ι) :
    Continuous (fun w : Inputs ι => A.mean (boundedTest (A.test i)) w) :=
  A.mean_continuous _

theorem feature_integrable (v : ι → ℝ) (i : ι) :
    Integrable (fun x => A.mean (boundedTest (A.test i)) (t,v,x)) (Q : Measure ℝ) :=
  (integrable_const _).mono'
    ((A.feature_continuous i).measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun _ => A.mean_bound ..)

theorem raw_bound (v : ι → ℝ) (i : ι) : ‖A.raw Q t v i‖ ≤ ‖A.B i‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := A.feature_integrable Q t v i
  have he := integral_mono_ae hi.norm (integrable_const (A.B i))
    (ae_of_all _ fun _ => A.mean_bound ..)
  simpa only [integral_const,probReal_univ,one_smul,B,norm_norm] using he

theorem raw_continuous : Continuous (A.raw Q t) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro v
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A.B i)
    (Eventually.of_forall fun w => (A.feature_integrable Q t w i).aestronglyMeasurable)
    (Eventually.of_forall fun w => ae_of_all _ fun _ => A.mean_bound ..)
    (integrable_const _) ?_
  exact ae_of_all _ fun x => ((A.feature_continuous i).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousAt

theorem supporting (v w : ι → ℝ) :
    A.Z Q t v + (∑ i, (w i - v i) * A.raw Q t v i) ≤ A.Z Q t w := by
  let G (i : ι) (x : ℝ) := (w i - v i) * A.mean (boundedTest (A.test i)) (t,v,x)
  have hi (i : ι) : Integrable (G i) (Q : Measure ℝ) :=
    (A.feature_integrable Q t v i).const_mul _
  have hh := integral_mono_ae ((A.psi_integrable Q t v).fun_add
    (integrable_finsetSum _ fun i _ => hi i)) (A.psi_integrable Q t w)
    (ae_of_all _ fun x => A.tangent t v w x)
  rw [integral_add (A.psi_integrable Q t v) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ fun i _ => hi i] at hh
  simp only [G,integral_const_mul] at hh
  exact hh

theorem monotone : MomentMonotone (A.raw Q t) := by
  intro v w
  have h₁ := A.supporting Q t v w
  have h₂ := A.supporting Q t w v
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib] at h₁ h₂ ⊢
  linarith

end Stage

end
end LSV.Calibration.CIR
