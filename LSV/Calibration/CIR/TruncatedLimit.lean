/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TruncatedSections

/-!
# Identifying the telescoping limit at fixed rank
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

variable (w : Inputs ι) (B : Barrier A.P A.U)

open Truncation
open Mode.Growth (const)
variable {r : ℝ}


variable {R : ℕ → ℝ} (hr : ∀ n, 0 < R n) (hl : Tendsto R atTop (𝓝 0))
include hr hl

theorem cut_average_limit {f : ℝ → ℝ} (hf : A.U.mode.Growth f) :
    Tendsto (fun n => A.avg w (fun y => cut A.P.ν (R n) y*f y)) atTop (𝓝 (A.avg w f)) := by
  have hn := A.P.positive
  have hi := hf.integrable w
  refine tendsto_integral_of_dominated_convergence
    (fun y => Truncation.cap A.P.ν * ‖(A.slice w).u y * f y‖)
    (fun n => (((cut_growth hn (hr n)).mul hf).integrable w).aestronglyMeasurable)
    (hi.norm.const_mul _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [mul_left_comm,norm_mul,Real.norm_of_nonneg (cut_bounds hn (hr n) hy).1]
    exact mul_le_mul_of_nonneg_right (cut_bounds hn (hr n) hy).2.1 (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simpa only [one_mul,Function.comp_apply] using
    (((cut_limit hn hy).comp hl).mul_const (f y)).const_mul ((A.slice w).u y)

theorem massR_limit : Tendsto (fun n => A.massR w (R n)) atTop (𝓝 1) := by
  simpa only [massR,mul_one,avg_const] using A.cut_average_limit w hr hl (Mode.Growth.const 1)

theorem motion_limit :
    Tendsto (fun n => A.motion w (R n)) atTop
      (𝓝 ((A.horizontal w.1 w.2.1).logM w.2.2)) := by
  let C := A.horizontal w.1 w.2.1
  let x := w.2.2
  have he : A.avg w (A.xScore w) = -C.logM x := by
    change (∫ y, (C.S x).u y * (C.f x y - C.logM x) ∂ray) = _
    simp only [mul_sub]
    rw [integral_sub (C.normalized x).1 ((C.S x).integrable.mul_const _),
      (C.normalized x).2,integral_mul_const,Slice.probability,one_mul,zero_sub]
  have hu := (A.cut_average_limit w hr hl (A.xScore_growth w)).neg
  have hv := (A.massR_limit w hr hl).add (hl.mul_const (A.M w))
  rw [he,neg_neg] at hu
  rw [zero_mul,add_zero] at hv
  simpa only [div_one] using! hu.div hv one_ne_zero

omit hr hl in
theorem motion_pair_integrable (hw : A.U.mode = .plain) (t : Ioi (0:ℝ)) (v : ι → ℝ)
    {μ : Measure ℝ} {J : ℝ → ℝ} (hi : Integrable J μ) (hr : 0 < r) :
    Integrable (fun x => J x * A.motion (t,v,x) r) μ := by
  obtain ⟨_,_,h⟩ := A.motion_bound t v hw
  exact hi.mul_bdd (A.motion_meas t v hr).aestronglyMeasurable (ae_of_all _ (h r hr))

theorem motion_pair_limit (hw : A.U.mode = .plain) (t : Ioi (0:ℝ)) (v : ι → ℝ)
    {μ : Measure ℝ} {J : ℝ → ℝ} (hi : Integrable J μ) :
    Tendsto (fun n => ∫ x, J x * A.motion (t,v,x) (R n) ∂μ) atTop
      (𝓝 (∫ x, J x * (A.horizontal t v).logM x ∂μ)) := by
  obtain ⟨K,_,h⟩ := A.motion_bound t v hw
  refine tendsto_integral_of_dominated_convergence (fun x => ‖J x‖ * K)
    (fun n => (A.motion_pair_integrable hw t v hi (hr n)).aestronglyMeasurable)
    (hi.norm.mul_const K) (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => (A.motion_limit (t,v,x) hr hl).const_mul _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ (hr n) x) (norm_nonneg _)
end Stage

end
end LSV.Calibration.CIR
