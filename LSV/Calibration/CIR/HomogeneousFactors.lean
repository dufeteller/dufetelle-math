/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HomogeneousLaw
import LSV.Calibration.CIR.MassBalance

/-!
# Spatial derivatives of the coefficients of a C² function of the conditional masses
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open scoped ContDiff
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ}
open Chain (area spanTime Pulse)
open Chain.Many (dot correction Homogeneous partialAt)
open Truncated.Expr (basis)
variable {c d K L : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) {o : ι}
  {φ : (ι → ℝ) → ℝ}

def ratioVector (z : ℝ × ℝ) (i : ι) := U.ratio (s i) z
def ratioTangent (z : ℝ × ℝ) (i : ι) := U.ratio (s i) z * U.dLog (s i) z

variable (φ) in
def massCoefficient (i : ι) (z : ℝ × ℝ) := partialAt φ i (U.ratioVector s z)

variable (φ) in
def massSlope (i : ι) (z : ℝ × ℝ) :=
  fderiv ℝ (partialAt φ i) (U.ratioVector s z) (U.ratioTangent s z)

omit [DecidableEq ι] [Fintype ι] in
theorem ratio_vector_meas : Measurable (U.ratioVector s) :=
  Measurable.of_eval fun i => U.ratio_meas (s i)

theorem mass_coefficient_meas (i : ι) : Measurable (U.massCoefficient s φ i) :=
  (Chain.Many.partial_meas φ i).comp (U.ratio_vector_meas s)

theorem mass_slope_meas (i : ι) : Measurable (U.massSlope s φ i) := by
  have hc : Continuous (fun w : ((ι → ℝ) →L[ℝ] ℝ) × (ι → ℝ) => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable (U.ratioTangent s) :=
    Measurable.of_eval fun j => (U.ratio_meas (s j)).mul (U.dLog_meas (s j))
  exact hc.measurable.comp
    (((measurable_fderiv ℝ (partialAt φ i)).comp (U.ratio_vector_meas s)).prodMk hm)

theorem mass_witness (H : Interior D c d) (hw : Integrable U.burden U.law)
    (h : Homogeneous φ) (i : ι) :
    Chain.Many.Witness c d (partialAt φ i) (U.vectorRep s)
      (U.massCoefficient s φ i) (U.massSlope s φ i) := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_mono H.times (U.sections (s j) hw))] with t ht
  filter_upwards [ae_all_iff.mpr (fun j => (ht j).identity),(ht i).values] with x hx hv
  have he : U.vectorRep s (t,x) = U.ratioVector s (t,x) := funext fun j => (hx j).1
  have hd : HasDerivAt (fun y => U.vectorRep s (t,y)) (U.ratioTangent s (t,x)) x :=
    hasDerivAt_pi.mpr fun j => (hx j).2
  have hf := (h.partial_smooth (p := U.ratioVector s (t,x))
    (fun j => U.ratio_pos _ hv) i).differentiableAt one_ne_zero
  refine ⟨congrArg _ he,?_⟩
  have hg : HasFDerivAt (partialAt φ i) (fderiv ℝ (partialAt φ i) (U.ratioVector s (t,x)))
      (U.vectorRep s (t,x)) := by rw [he]; exact hf.hasFDerivAt
  exact hg.comp_hasDerivAt x hd

theorem mass_smooth (h : Homogeneous φ) (i : ι) :
    ContDiffOn ℝ 1 (partialAt φ i) (Icc (fun _ => 1/3) (fun j => cap P (s j))) :=
  fun p hp => (h.partial_smooth (fun j => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3)
    (hp.1 j)) i).contDiffWithinAt

end Quadratic.Construction
end
end LSV.Calibration.CIR
