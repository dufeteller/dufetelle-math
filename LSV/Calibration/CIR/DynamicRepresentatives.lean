/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicTerms

/-!
# Continuous spatial sections of the actual ratios and their reference weights
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}


def cap (P : Parameters) (n : ℕ) := 3*C P.ν/radius n

theorem cap_one (P : Parameters) (n : ℕ) : 1 ≤ cap P n :=
  (le_div_iff₀ (radius_pos _)).mpr (by linarith [radius_le n,SmoothCut.one_le P.ν])

abbrev logWeight := Chain.logRep (U.biased 0) (U.response 0)
abbrev logB := Chain.logRep (U.ratio n) (U.dLog n)
def weightRep (z : ℝ × ℝ) := exp (U.logWeight z)
def ratioRep (z : ℝ × ℝ) := exp (U.logB n z)

theorem weightRep_meas : Measurable U.weightRep :=
  continuous_exp.measurable.comp (Chain.logRep_meas (U.S_meas _) (U.response_meas 0))

theorem ratioRep_meas : Measurable (U.ratioRep n) :=
  continuous_exp.measurable.comp (Chain.logRep_meas (U.ratio_meas n) (U.dLog_meas n))

structure Sections (t : ℝ) : Prop where
  w : Chain.LogLine (row U.logWeight t) (row (U.biased 0) t) (row (U.response 0) t)
  b : Chain.LogLine (row (U.logB n) t) (row (U.ratio n) t) (row (U.dLog n) t)
  values : ∀ᵐ x, U.Values (t,x)

theorem sections (hw : Integrable U.burden U.law) :
    ∀ᵐ t ∂Fisher.times D.T, U.Sections n t := by
  filter_upwards [U.log_biased 0 hw,U.log_ratio n hw,
    Measure.ae_ae_of_ae_prod (U.plane_ac.ae_le U.paid_values)] with t ht ht' hv
  exact ⟨Chain.log_section (hv.mono fun _ hx => U.biased_pos 0 hx) ht,
    Chain.log_section (hv.mono fun _ hx => U.ratio_pos n hx) ht',hv⟩

namespace Sections
variable {U n} {t : ℝ} (H : U.Sections n t)
include H

theorem weight_le (x : ℝ) : U.weightRep (t,x) ≤ 1 :=
  (H.w.bounds zero_le_one (H.values.mono fun _ hx =>
    Ioc_subset_Icc_self (U.first_range hx)) x).2

theorem bounds (x : ℝ) : U.ratioRep n (t,x) ∈ Icc (1/3) (cap P n) :=
  H.b.bounds ((show (1:ℝ)/3 ≤ 1 by norm_num).trans (cap_one P n)) (H.values.mono fun _ hx => U.ratio_bounds n hx) x

theorem identity : ∀ᵐ x, U.ratioRep n (t,x) = U.ratio n (t,x) ∧
    HasDerivAt (row (U.ratioRep n) t) (U.ratio n (t,x)*U.dLog n (t,x)) x := by
  filter_upwards [H.b.eq,H.b.diff] with x hx hd
  refine ⟨hx,?_⟩
  have he := hd.exp
  rw [hx] at he
  exact he

end Sections

theorem weight_eq (hw : Integrable U.burden U.law) :
    U.weightRep =ᵐ[Fisher.plane D.T] U.biased 0 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun U.weightRep_meas (U.S_meas _))).mpr
  filter_upwards [U.sections 0 hw] with t ht
  exact ht.w.eq

theorem data (H : Interior D c d) (hw : Integrable U.burden U.law) :
    Chain.Data (1/3) (cap P n) c d (U.densityMass n) (U.densityMass 0) (U.ratioRep n) := by
  have hr := U.terms n H hw
  have hs := U.terms 0 H hw
  refine ⟨hr.pm,hs.pm,?_⟩
  filter_upwards [ae_mono H.times (U.sections n hw),hr.pi.prod_right_ae,
    hs.pi.prod_right_ae,ae_mono H.times (ae_restrict_mem measurableSet_Ioc)] with t ht hf hg hu
  refine ⟨Chain.row_meas hr.pm t,Chain.row_meas hs.pm t,hf,hg,?_,?_,
    continuous_exp.comp ht.b.cont,ht.bounds⟩
  · exact ht.values.mono fun x hx =>
      mul_pos (U.F.q.positive _ hu x) (U.ℒ_bounds hx.fibre).1
  filter_upwards [ht.values,ht.identity] with x hx he
  simp only [row,densityMass,he.1,U.layer_ratio n hx,U.layer_zero]
  ring

end Quadratic.Construction
end
end LSV.Calibration.CIR
