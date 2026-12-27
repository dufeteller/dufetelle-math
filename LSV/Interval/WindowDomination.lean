/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Window

/-!
# Domination uniform in time, price and bounded sets of parameters

The exponential tilt absorbs R and the time derivative of U with only
half of its confinement rate. This also applies when the coefficient
depends on the full price-factor state and the factor interval is open.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

abbrev Parameter (ι : Type*) := ℝ × (ι → ℝ) × ℝ

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

namespace Window
variable (W : Window P ι)

def atParam (w : Parameter ι) := (W.family w.1).fibre w.2.1 w.2.2

def growth (s y : ℝ) := P.R (W.time s,y) + |P.Ut (W.time s,y)|

omit [Fintype ι] in
theorem growth_lower (s : ℝ) {y : ℝ} (hy : y ∈ d.I) :
    1 ≤ W.growth s y := by
  have ht := (W.family s).ht
  exact ((P.one_le ht hy).trans (P.upper _ ht _ hy)).trans
    (le_add_of_nonneg_right (abs_nonneg _))

theorem uniform_majorant (M : ℝ) :
    ∃ G : ℝ → ℝ, Integrable G d.factor ∧
      ∀ w : Parameter ι, ‖w.2.1‖ ≤ M → ∀ y ∈ d.I,
        exp ((W.atParam w).exponent y) * W.growth w.1 y ≤ G y := by
  let b := W.L / d.T^2 / 2
  have hb : 0 < b := half_pos (div_pos W.hL (pow_pos d.T_pos 2))
  obtain ⟨A,hA,h⟩ := P.envelope b hb
  refine ⟨fun y => A * (exp (W.radius M) * exp (-(b*P.c)*y^2)),
    (((integrable_exp_neg_mul_sq (mul_pos hb P.c_pos)).const_mul _).const_mul _).integrableOn,?_⟩
  intro w hw y hy
  let f := W.atParam w
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  have he : b ≤ f.a / 2 :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left W.hL.le (pow_pos (W.time_pos w.1) 2)
        (pow_le_pow_left₀ (W.time_pos _).le (W.time_mem w.1).2 2)) (by norm_num)
  have hg : W.growth w.1 y ≤ A * exp (f.a / 2 * P.U (f.t,y)) := by
    have hh := h _ f.ht _ hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right he (P.pos f.ht hy).le)) hA.le)
    change P.R (f.t,y) + |P.Ut (f.t,y)| ≤ _
    linarith [abs_nonneg (P.Uy (f.t,y)),abs_nonneg (P.Uyy (f.t,y))]
  have hz : ∀ u ∈ d.I, |f.z u| ≤ W.radius M :=
    fun u _ => ((W.family w.1).z_bound hw w.2.2 u).trans (W.bound_le w.1 hM)
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hA.le
  refine (f.gaussian_bound hz hy).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right he P.c_pos.le))
    (sq_nonneg _)

theorem atParam_continuous {y : ℝ} (hy : y ∈ d.I) :
    Continuous (fun w : Parameter ι => (W.atParam w).exponent y) := by
  have hu : Continuous (fun w : Parameter ι => P.U (W.time w.1,y)) :=
    (P.continuous P.U (by simp)).comp_continuous
      ((W.time_continuous.comp continuous_fst).prodMk continuous_const)
      (fun w => ⟨(W.family w.1).ht,hy⟩)
  have ht := W.time_continuous
  have ht' (s : ℝ) : W.time s ≠ 0 := (W.time_pos s).ne'
  have hφ (i : ι) := (W.test i).continuous
  change Continuous (fun w : Parameter ι =>
    (∑ i, w.2.1 i * W.test i (w.2.2,y)) / (W.time w.1)^2 -
      W.L / (W.time w.1)^2 * P.U (W.time w.1,y))
  fun_prop (disch := simp [ht'])

theorem continuous_integral (g : Parameter ι → ℝ → ℝ)
    (hm : ∀ w, Measurable (g w)) (hc : ∀ y ∈ d.I, Continuous (fun w => g w y))
    (hb : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M →
      ∀ y ∈ d.I, ‖g w y‖ ≤ C * W.growth w.1 y) :
    Continuous (fun w => ∫ y, exp ((W.atParam w).exponent y) * g w y ∂d.factor) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  let M := ‖w.2.1‖ + 1
  obtain ⟨C,hC,h⟩ := hb M (by unfold M; positivity)
  obtain ⟨G,hi,hg⟩ := W.uniform_majorant M
  refine continuousAt_of_dominated ?_ ?_ (hi.const_mul C) ?_
  · exact Eventually.of_forall fun v =>
      ((W.atParam v).measurable_exponent.exp.mul (hm v)).aestronglyMeasurable
  · have hh : ∀ᶠ u : Parameter ι in 𝓝 w, ‖u.2.1‖ < M :=
      ((continuous_fst.comp continuous_snd).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖w.2.1‖ < M by unfold M; linarith)))
    filter_upwards [hh] with u hu
    filter_upwards [d.ae_factor] with y hy
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (h _ hu.le _ hy) (exp_pos _).le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg _ hu.le _ hy) hC
  · filter_upwards [d.ae_factor] with y hy
    exact ((continuous_exp.comp (W.atParam_continuous hy)).mul (hc _ hy)).continuousAt

theorem partition_continuous : Continuous (fun w => (W.atParam w).Z) := by
  simpa only [Fibre.Z,mul_one] using W.continuous_integral (fun _ _ => 1)
    (fun _ => measurable_const) (fun _ _ => continuous_const)
    (fun _ _ => ⟨1,zero_le_one,fun w _ y hy => by simpa using W.growth_lower w.1 hy⟩)

end Window
end
end LSV.Interval
