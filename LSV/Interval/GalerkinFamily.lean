/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FreeEnergy
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The finite family at a fixed time

All observable moments are computed by integrating the conditional law
against the prescribed price marginal. The price marginal can be any
probability measure. No density or moments of the price are required.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d}

/-- At positive time the entropy scale is t² and the potential weight is L.
Keeping the two constants separate also covers the initial projection. -/
structure Family (P : Potential d) (ι : Type*) where
  t : ℝ
  ht : t ∈ Icc 0 d.T
  scale : ℝ
  scale_pos : 0 < scale
  L : ℝ
  L_pos : 0 < L
  test : ι → (ℝ × ℝ →ᵇ ℝ)

namespace Family

variable {ι : Type*} [Fintype ι] (A : Family P ι)

def z (θ : ι → ℝ) (x y : ℝ) := (∑ i, θ i * A.test i (x,y)) / A.scale

def bound (M : ℝ) := (∑ i, M * ‖A.test i‖) / A.scale

theorem z_bound {θ : ι → ℝ} {M : ℝ} (h : ‖θ‖ ≤ M) (x y : ℝ) :
    |A.z θ x y| ≤ A.bound M := by
  rw [z,abs_div,abs_of_pos A.scale_pos,bound]
  apply div_le_div_of_nonneg_right _ A.scale_pos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul ((norm_le_pi_norm θ i).trans h) ((A.test i).norm_coe_le_norm _)
    (abs_nonneg _) ((norm_nonneg _).trans h)

def fibre (θ : ι → ℝ) (x : ℝ) : Fibre P where
  t := A.t
  ht := A.ht
  a := A.L / A.scale
  ha := div_pos A.L_pos A.scale_pos
  z := A.z θ x
  mz := by
    unfold z
    have hc (i : ι) := (A.test i).continuous
    fun_prop
  bounded := ⟨A.bound ‖θ‖,fun y _ => A.z_bound le_rfl x y⟩

theorem marginal (θ : ι → ℝ) (x q : ℝ) :
    (∫ y, q * (A.fibre θ x).u y ∂d.factor) = q := by
  rw [integral_const_mul, (A.fibre θ x).mass,mul_one]

/-- Joint continuity in the finite parameters and price. Integrating over
an unbounded interval is justified by a majorant local in the parameters
and independent of the price. -/
theorem continuous_numerator (k : ℝ × ℝ →ᵇ ℝ) :
    Continuous (fun w : (ι → ℝ) × ℝ =>
      ∫ y, exp ((A.fibre w.1 w.2).exponent y) * k (w.2,y) ∂d.factor) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  let M := ‖w.1‖ + 1
  let b := A.L / A.scale / 2 * P.c
  have hb : 0 < b := mul_pos (half_pos (div_pos A.L_pos A.scale_pos)) P.c_pos
  have hi : Integrable (fun y => exp (A.bound M) * exp (-b * y^2) * ‖k‖) d.factor :=
    (((integrable_exp_neg_mul_sq hb).const_mul _).mul_const _).integrableOn
  refine continuousAt_of_dominated ?_ ?_ hi ?_
  · refine Eventually.of_forall fun v => ?_
    exact ((A.fibre v.1 v.2).measurable_exponent.exp.mul
      (k.continuous.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · have hn : ∀ᶠ v : (ι → ℝ) × ℝ in 𝓝 w, ‖v.1‖ < M :=
      (continuous_fst.norm.continuousAt.eventually (gt_mem_nhds (by unfold M; linarith)))
    filter_upwards [hn] with v hv
    filter_upwards [d.ae_factor] with y hy
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul _ (k.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    let f := A.fibre v.1 v.2
    have h := f.gaussian_bound (fun u _ => A.z_bound hv.le v.2 u) hy
    exact (le_mul_of_one_le_right (exp_pos _).le
      (one_le_exp_iff.mpr (mul_pos (half_pos f.ha) (P.pos f.ht hy)).le)).trans h
  · refine ae_of_all _ fun y => ?_
    change ContinuousAt (fun v : (ι → ℝ) × ℝ =>
      exp (A.z v.1 v.2 y - A.L / A.scale * P.U (A.t,y)) * k (v.2,y)) w
    have hc (i : ι) := (A.test i).continuous
    have hk := k.continuous
    unfold z
    fun_prop

theorem continuous_Z :
    Continuous (fun w : (ι → ℝ) × ℝ => (A.fibre w.1 w.2).Z) := by
  simpa only [BoundedContinuousFunction.coe_one,Pi.one_apply,mul_one,Fibre.Z] using
    A.continuous_numerator 1

def conditional (θ : ι → ℝ) (x : ℝ) (i : ι) :=
  ∫ y, A.test i (x,y) ∂(A.fibre θ x).law

theorem continuous_conditional (i : ι) :
    Continuous (fun w : (ι → ℝ) × ℝ => A.conditional w.1 w.2 i) := by
  have hc := (A.continuous_numerator (A.test i)).div A.continuous_Z
    (fun w => (A.fibre w.1 w.2).Z_pos.ne')
  have he (θ : ι → ℝ) (x : ℝ) : A.conditional θ x i =
      (∫ y, exp ((A.fibre θ x).exponent y) * A.test i (x,y) ∂d.factor) /
        (A.fibre θ x).Z := by
    rw [conditional,Fibre.average, ← integral_div]
    simp only [Fibre.u,div_mul_eq_mul_div]
  simp_rw [he]
  exact hc

theorem conditional_bound (θ : ι → ℝ) (x : ℝ) (i : ι) :
    ‖A.conditional θ x i‖ ≤ ‖A.test i‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := (A.fibre θ x).law)
    (f := fun y => A.test i (x,y)) (ae_of_all _ fun _ => (A.test i).norm_coe_le_norm _)
  simpa only [probReal_univ,mul_one,conditional] using h

variable (Q : ProbabilityMeasure ℝ)

def raw (θ : ι → ℝ) (i : ι) := ∫ x, A.conditional θ x i ∂(Q : Measure ℝ)

theorem conditional_integrable (θ : ι → ℝ) (i : ι) :
    Integrable (fun x => A.conditional θ x i) (Q : Measure ℝ) :=
  Integrable.of_bound
    ((A.continuous_conditional i).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    _ (ae_of_all _ fun x => A.conditional_bound θ x i)

private theorem continuous_left_section {E : Type*} [TopologicalSpace E]
    (F : E → ℝ → ℝ) (hc : Continuous (fun w : E × ℝ => F w.1 w.2)) (x : ℝ) :
    Continuous (fun θ => F θ x) :=
  hc.comp (show Continuous (fun θ : E => (θ,x)) from continuous_id.prodMk continuous_const)

theorem continuous_raw : Continuous (A.raw Q) := by
  apply continuous_pi
  intro i
  have hh := continuous_left_section (fun θ x => A.conditional θ x i)
    (A.continuous_conditional i)
  exact continuous_of_dominated (F := fun θ x => A.conditional θ x i)
    (μ := (Q : Measure ℝ)) (bound := fun _ => ‖A.test i‖)
    (fun θ => (A.conditional_integrable Q θ i).aestronglyMeasurable)
    (fun θ => ae_of_all _ fun x => A.conditional_bound θ x i)
    (integrable_const _) (ae_of_all _ hh)

theorem raw_bound (θ : ι → ℝ) (i : ι) : ‖A.raw Q θ i‖ ≤ ‖A.test i‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := (Q : Measure ℝ))
    (f := fun x => A.conditional θ x i) (ae_of_all _ fun x => A.conditional_bound θ x i)
  simpa only [probReal_univ,mul_one,raw] using h

end Family
end
end LSV.Interval
