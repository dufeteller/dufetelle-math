/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceOccupation

/-!
# Pointwise convergence of the spatial regularizations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}

open V5 (mesh mesh_pos mesh_limit)
variable {b : Field}


structure Multiplier (T : ℝ) (b : Field) : Prop where
  bound : Bdd b
  nonnegative : ∀ z, 0 ≤ b z
  spatial : ∀ t ∈ Ioc 0 T, Continuous (fun x => b (t,x))

theorem unit (T : ℝ) : Multiplier T (fun _ => 1) :=
  ⟨Bdd.const 1,fun _ => zero_le_one,fun _ _ => continuous_const⟩

theorem section_integrable (hb : Bdd b) (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    Integrable (fun y => b (t,y)) (μ : Measure ℝ) :=
  hb.integrable (measurable_const.prodMk measurable_id)

theorem Multiplier.positive (h : Multiplier T b) (hδ : 0 < δ) (Q : ℝ → ProbabilityMeasure ℝ)
    (z : ℝ × ℝ) : 0 ≤ smoothed Q b δ z :=
  integral_nonneg fun _ => mul_nonneg (kernel_nonneg hδ _) (h.nonnegative _)

theorem smooth_limit_at {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hrho : Tendsto ρ atTop (𝓝 0))
    (h : Multiplier T b) (ht : t ∈ Ioc 0 T) (x : ℝ) :
    Tendsto (fun n => smoothed Q b (ρ n) (t,x)) atTop (𝓝 (q.q (t,x)*b (t,x))) := by
  let f (y : ℝ) := q.q (t,y)*b (t,y)
  have hc : Continuous f := (q.continuous _ ht).mul (h.spatial _ ht)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨r,hr,hu⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) (ε/2) (half_pos he)
  filter_upwards [hrho.eventually (gt_mem_nhds hr)] with n hn
  let k := kernel (ρ n)
  have hi : Integrable (fun y => k (x-y)) := (kernel_integrable (hρ n)).comp_sub_left x
  have hm : (∫ y, k (x-y)) = 1 :=
    (integral_sub_left_eq_self k volume x).trans (kernel_mass (hρ n))
  have hj := convolution_integrable (kernel_smooth _).continuous (kernel_compact (hρ n))
    (section_integrable h.bound t (Q t)) x
  obtain ⟨hi',he'⟩ := Score.density_integral q ht hj
  have hg : smoothed Q b (ρ n) (t,x) = ∫ y, q.q (t,y)*(k (x-y)*b (t,y)) := he'.symm
  have hh : (∫ y, k (x-y)*f x) = f x := by rw [integral_mul_const,hm,one_mul]
  change dist (smoothed Q b (ρ n) (t,x)) (f x) < ε
  rw [dist_eq_norm,hg,← hh,← integral_sub hi' (hi.mul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) ?_) ?_
  · filter_upwards with y
    change ‖q.q (t,y)*(k (x-y)*b (t,y)) - k (x-y)*f x‖ ≤ _
    rw [show q.q (t,y)*(k (x-y)*b (t,y)) = k (x-y)*f y from mul_left_comm ..,
      ← mul_sub,norm_mul,Real.norm_of_nonneg (kernel_nonneg (hρ n) _)]
    by_cases hz : k (x-y) = 0
    · simp [k] at hz
      simp [k,hz]
    have hs : |x-y| ≤ ρ n := abs_le.mpr
      (kernel_support (hρ n) (subset_tsupport _ hz))
    have hl := hu (show dist y x < r by rw [dist_comm,Real.dist_eq]; exact hs.trans_lt hn)
    rw [dist_eq_norm] at hl
    exact mul_le_mul_of_nonneg_left hl.le (kernel_nonneg (hρ n) _)
  rw [integral_mul_const,hm,one_mul]
  exact half_lt_self he

theorem smooth_limit (h : Multiplier T b) (ht : t ∈ Ioc 0 T) (x : ℝ) :
    Tendsto (fun n => smoothed Q b (mesh n) (t,x)) atTop (𝓝 (q.q (t,x)*b (t,x))) :=
  smooth_limit_at q mesh_pos mesh_limit h ht x

end Fisher

end
end LSV.Calibration.CIR
