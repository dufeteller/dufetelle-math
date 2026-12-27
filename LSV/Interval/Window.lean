/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ConditionalFlux
import Mathlib.Topology.Order.ProjIcc

/-!
# Time-varying Galerkin family away from zero

Times outside the working interval are clamped to its endpoints.
The lower bound τ on time is only for a fixed approximation. It is
not used in any estimate claimed uniform in the rank.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*}

structure Window (P : Potential d) (ι : Type*) where
  test : ι → (ℝ × ℝ →ᵇ ℝ)
  L : ℝ
  hL : 0 < L
  τ : ℝ
  hτ : τ ∈ Ioc 0 d.T

namespace Window
variable (W : Window P ι)

def time (s : ℝ) : ℝ := projIcc W.τ d.T W.hτ.2 s

theorem time_mem (s : ℝ) : W.time s ∈ Icc W.τ d.T :=
  (projIcc W.τ d.T W.hτ.2 s).property

theorem time_pos (s : ℝ) : 0 < W.time s := W.hτ.1.trans_le (W.time_mem s).1

theorem time_eq {s : ℝ} (hs : s ∈ Icc W.τ d.T) : W.time s = s := by
  rw [time,projIcc_of_mem _ hs]

theorem time_continuous : Continuous W.time :=
  continuous_subtype_val.comp continuous_projIcc

def family (s : ℝ) : Family P ι where
  t := W.time s
  ht := ⟨(W.time_pos _).le,(W.time_mem s).2⟩
  scale := (W.time s)^2
  scale_pos := pow_pos (W.time_pos _) _
  L := W.L
  L_pos := W.hL
  test := W.test

variable [Fintype ι]

def radius (M : ℝ) := (∑ i, M * ‖W.test i‖) / W.τ^2

theorem radius_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ W.radius M := by
  unfold radius
  positivity

theorem bound_le (s : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    (W.family s).bound M ≤ W.radius M :=
  div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg hM (norm_nonneg _))
    (pow_pos W.hτ.1 2) (pow_le_pow_left₀ W.hτ.1.le (W.time_mem s).1 2)

def rate := W.L / d.T^2 * P.c

omit [Fintype ι] in
theorem rate_pos : 0 < W.rate :=
  mul_pos (div_pos W.hL (pow_pos d.T_pos 2)) P.c_pos

theorem majorant (s : ℝ) (θ : ι → ℝ) (x : ℝ) {y : ℝ} (hy : y ∈ d.I) :
    exp (((W.family s).fibre θ x).exponent y) ≤
      exp (W.radius ‖θ‖) * exp (-W.rate*y^2) := by
  have hz := ((le_abs_self _).trans ((W.family s).z_bound (θ := θ) le_rfl x y)).trans
    (W.bound_le s (norm_nonneg θ))
  have hl : W.L / d.T^2 ≤ W.L / (W.time s)^2 :=
    div_le_div_of_nonneg_left W.hL.le (pow_pos (W.time_pos s) 2)
      (pow_le_pow_left₀ (W.time_pos s).le (W.time_mem s).2 2)
  have hy' : P.c * y^2 ≤ P.U (W.time s,y) := by
    have hh : W.time s ∈ Icc 0 d.T := (W.family s).ht
    linarith [P.lower _ hh _ hy]
  have h := mul_le_mul hl hy' (mul_nonneg P.c_pos.le (sq_nonneg _))
    (div_pos W.hL (pow_pos (W.time_pos _) 2)).le
  rw [← exp_add,exp_le_exp,rate]
  change (W.family s).z θ x y - W.L / (W.time s)^2 * P.U (W.time s,y) ≤ _
  linarith

theorem exponent_continuous (θ : ι → ℝ) {y : ℝ} (hy : y ∈ d.I) :
    Continuous (fun w : ℝ × ℝ => ((W.family w.1).fibre θ w.2).exponent y) := by
  have hu : Continuous (fun w : ℝ × ℝ => P.U (W.time w.1,y)) :=
    (P.continuous P.U (by simp)).comp_continuous
      ((W.time_continuous.comp continuous_fst).prodMk continuous_const)
      (fun w => ⟨(W.family w.1).ht,hy⟩)
  have ht := W.time_continuous
  have ht' (s : ℝ) : W.time s ≠ 0 := (W.time_pos s).ne'
  have hφ (i : ι) := (W.test i).continuous
  change Continuous (fun w : ℝ × ℝ =>
    (∑ i, θ i * W.test i (w.2,y)) / (W.time w.1)^2 -
      W.L / (W.time w.1)^2 * P.U (W.time w.1,y))
  fun_prop (disch := simp [ht'])

theorem numerator_continuous (θ : ι → ℝ) (k : ℝ × ℝ →ᵇ ℝ) :
    Continuous (fun w : ℝ × ℝ =>
      ∫ y, exp (((W.family w.1).fibre θ w.2).exponent y) * k (w.2,y) ∂d.factor) := by
  have hi : Integrable (fun y => exp (W.radius ‖θ‖) * exp (-W.rate*y^2) * ‖k‖) d.factor :=
    (((integrable_exp_neg_mul_sq W.rate_pos).const_mul _).mul_const _).integrableOn
  refine continuous_of_dominated ?_ ?_ hi ?_
  · intro w
    exact (((W.family w.1).fibre θ w.2).measurable_exponent.exp.mul
      (k.continuous.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · intro w
    filter_upwards [d.ae_factor] with y hy
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (W.majorant _ θ _ hy) (k.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  · filter_upwards [d.ae_factor] with y hy
    exact (continuous_exp.comp (W.exponent_continuous θ hy)).mul
      (k.continuous.comp (continuous_snd.prodMk continuous_const))

theorem conditional_continuous (θ : ι → ℝ) (i : ι) :
    Continuous (fun w : ℝ × ℝ => (W.family w.1).conditional θ w.2 i) := by
  have hz : Continuous (fun w : ℝ × ℝ => ((W.family w.1).fibre θ w.2).Z) := by
    simpa only [BoundedContinuousFunction.coe_one,Pi.one_apply,mul_one,Fibre.Z] using
      W.numerator_continuous θ 1
  have hc := (W.numerator_continuous θ (W.test i)).div hz
    (fun w => ((W.family w.1).fibre θ w.2).Z_pos.ne')
  have he (w : ℝ × ℝ) : (W.family w.1).conditional θ w.2 i =
      (∫ y, exp (((W.family w.1).fibre θ w.2).exponent y) * W.test i (w.2,y) ∂d.factor) /
        ((W.family w.1).fibre θ w.2).Z := by
    rw [Family.conditional,Fibre.average,← integral_div]
    simp only [Fibre.u,div_mul_eq_mul_div]
    rfl
  simp_rw [he]
  exact hc

/-- Continuity of the scalar marginal only enters through a continuous
realization. No continuity of b, η or the correlation is used. -/
theorem continuous_raw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Q : ℝ → ProbabilityMeasure ℝ) (Z : ℝ → Ω → ℝ)
    (hZ : ∀ s, Measurable (Z s)) (hc : ∀ ω, Continuous (fun s => Z s ω))
    (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ)) (θ : ι → ℝ) :
    Continuous (fun s => (W.family s).raw (Q s) θ) := by
  apply continuous_pi
  intro i
  let G (s : ℝ) (ω : Ω) := (W.family s).conditional θ (Z s ω) i
  have hfun (s : ℝ) : Continuous (fun x => (W.family s).conditional θ x i) := by
    simpa only [Function.comp_def] using (W.conditional_continuous θ i).comp
      (show Continuous (fun x : ℝ => (s,x)) from continuous_const.prodMk continuous_id)
  have he (s : ℝ) : (W.family s).raw (Q s) θ i = ∫ ω, G s ω ∂ν := by
    rw [Family.raw,← hQ, integral_map (hZ s).aemeasurable (hfun s).aestronglyMeasurable]
  simp_rw [he]
  apply continuous_of_dominated (bound := fun _ => ‖W.test i‖)
  · exact fun s => ((hfun s).measurable.comp (hZ s)).aestronglyMeasurable
  · exact fun s => ae_of_all _ fun ω => (W.family s).conditional_bound θ (Z s ω) i
  · exact integrable_const _
  · refine ae_of_all _ fun ω => ?_
    simpa only [Function.comp_def,G] using (W.conditional_continuous θ i).comp
      (show Continuous (fun s => (s,Z s ω)) from continuous_id.prodMk (hc ω))

end Window
end
end LSV.Interval
