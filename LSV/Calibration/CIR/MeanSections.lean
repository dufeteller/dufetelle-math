/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PlainCurrent
import LSV.Calibration.CIR.LineIntegral

/-!
# Spatial sections of the log conditional mean and its inverse square root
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

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

open LSV.Interval (SectionDerivative)
def logMean (x : ℝ) := log (A.M (t,v,x))
def inverseRoot (x : ℝ) := (√(A.M (t,v,x)))⁻¹

theorem mean_sections_bound (g : ℝ → ℝ) (hg : Continuous (fun x => g (A.M (t,v,x)))) :
    ∃ B, ∀ x, ‖g (A.M (t,v,x))‖ ≤ B := by
  obtain ⟨B,hB⟩ := A.support_compact.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max B ‖g (A.M (t,0,0))‖,fun x => ?_⟩
  by_cases hx : x ∈ A.supportSet
  · exact (hB _ hx).trans (le_max_left ..)
  rw [M,A.slice_outside t v hx]
  exact le_max_right ..

theorem logMean_continuous : Continuous (A.logMean t v) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((A.horizontal t v).log_mean_diff x).continuousAt

theorem inverseRoot_continuous : Continuous (A.inverseRoot t v) :=
  ((A.M_continuous.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_id))).sqrt).inv₀ (fun _ => (sqrt_pos_of_pos (A.M_pos _)).ne')

theorem logMean_bound : ∃ B, ∀ x, ‖A.logMean t v x‖ ≤ B :=
  A.mean_sections_bound t v log (A.logMean_continuous t v)

theorem inverseRoot_bound : ∃ B, ∀ x, ‖A.inverseRoot t v x‖ ≤ B :=
  A.mean_sections_bound t v (fun z => (√z)⁻¹) (A.inverseRoot_continuous t v)

theorem inverseRoot_diff (x : ℝ) :
    HasDerivAt (A.inverseRoot t v)
      (-(A.horizontal t v).logM x/2*A.inverseRoot t v x) x := by
  let C := A.horizontal t v
  have he : A.inverseRoot t v = fun z => exp (-log (C.S z).M/2) := by
    funext z
    rw [neg_div,exp_neg,exp_half,exp_log (C.S z).M_pos]
    rfl
  rw [he]
  simpa only [mul_comm] using! (((C.log_mean_diff x).neg.div_const (2:ℝ)).exp)

variable (hw : A.U.mode = .plain)

include hw in
theorem logM_continuous : Continuous (A.horizontal t v).logM := by
  rw [← funext (A.current_plain t v hw)]
  exact (A.current_smooth t v).continuous

include hw in
theorem logM_bound : ∃ B, ∀ x, ‖(A.horizontal t v).logM x‖ ≤ B := by
  rw [← funext (A.current_plain t v hw)]
  exact (A.current_compact t v).exists_bound_of_continuous (A.current_smooth t v).continuous

theorem smooth_section {f F : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (F x) x) (hc : Continuous F) :
    SectionDerivative univ f F := by
  have hu : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv,show deriv f = F from funext fun x => (hd x).deriv]
    exact ⟨fun x => (hd x).differentiableAt,hc⟩
  exact ⟨f,EventuallyEq.rfl,fun _ _ _ _ => hu.contDiffOn.absolutelyContinuousOnInterval,
    ae_of_all _ hd⟩

include hw in
theorem logMean_section :
    SectionDerivative univ (A.logMean t v) (A.horizontal t v).logM :=
  smooth_section (A.horizontal t v).log_mean_diff (A.logM_continuous t v hw)

include hw in
theorem inverseRoot_section :
    SectionDerivative univ (A.inverseRoot t v)
      (fun x => -(A.horizontal t v).logM x/2*A.inverseRoot t v x) :=
  smooth_section (A.inverseRoot_diff t v) (((A.logM_continuous t v hw).neg.div_const _).mul
    (A.inverseRoot_continuous t v))

end Stage

end
end LSV.Calibration.CIR
