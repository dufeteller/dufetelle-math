/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.IntegratedRate
import LSV.Interval.WindowDomination

/-!
# Uniform domination on a fixed positive time interval

A bound on the Euclidean parameters suffices, with no restriction
on price. The majorant comes from (5) at its given rate.
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


structure Band (P : Potential d) (ι : Type) where
  A : Stage P ι
  large : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L
  τ : ℝ
  hτ : τ ∈ Ioc 0 d.T

namespace Band
variable (W : Band P ι)
def time (s : ℝ) : ℝ := projIcc W.τ d.T W.hτ.2 s

omit [Fintype ι] in
theorem time_mem (s : ℝ) : W.time s ∈ Icc W.τ d.T :=
  (projIcc W.τ d.T W.hτ.2 s).property

omit [Fintype ι] in
theorem time_pos (s : ℝ) : 0 < W.time s := W.hτ.1.trans_le (W.time_mem s).1

omit [Fintype ι] in
theorem time_eq {s : ℝ} (hs : s ∈ Icc W.τ d.T) : W.time s = s := by
  rw [time,projIcc_of_mem _ hs]

omit [Fintype ι] in
theorem time_continuous : Continuous W.time :=
  continuous_subtype_val.comp continuous_projIcc


def date (s : ℝ) : Ioc (0:ℝ) d.T := ⟨W.time s,W.time_pos s,(W.time_mem s).2⟩
def family (s : ℝ) := W.A.atTime (W.date s)
def E (w : Parameter ι) := (W.family w.1).exponent w.2.1 w.2.2
def Z (w : Parameter ι) := (W.family w.1).partition w.2.1 w.2.2

theorem Z_pos (w : Parameter ι) : 0 < W.Z w := (W.family _).partition_pos _ _

omit [Fintype ι] in
theorem time_domain (s : ℝ) : W.time s ∈ Icc 0 d.T :=
  ⟨(W.time_pos _).le,(W.time_mem s).2⟩

def growth (s y : ℝ) := P.R (W.time s,y) + |P.Ut (W.time s,y)|

omit [Fintype ι] in
theorem growth_lower (s : ℝ) {y : ℝ} (hy : y ∈ d.I) :
    1 ≤ W.growth s y :=
  ((P.lower _ (W.time_domain s) _ hy).trans (P.upper _ (W.time_domain s) _ hy)).trans
    (le_add_of_nonneg_right (abs_nonneg _))

def radius (M : ℝ) := ∑ i, M * ‖W.A.test i‖

theorem numerator_bound {M : ℝ} (w : Parameter ι) (hw : ‖w.2.1‖ ≤ M) (y : ℝ) :
    |∑ i, w.2.1 i * W.A.test i (w.2.2,y)| ≤ W.radius M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hi := (norm_le_pi_norm w.2.1 i).trans hw
  exact mul_le_mul hi ((W.A.test i).norm_coe_le_norm _) (abs_nonneg _)
    ((norm_nonneg _).trans hw)

theorem uniform_majorant (M : ℝ) :
    ∃ G : ℝ → ℝ, IntegrableOn G d.I ∧
      ∀ w : Parameter ι, ‖w.2.1‖ ≤ M → ∀ y ∈ d.I,
        exp (W.E w y) * W.growth w.1 y ≤ G y := by
  obtain ⟨C,hC,h⟩ := P.dominated_fourth (rate' := P.rate + 4*P.alpha) le_rfl
  refine ⟨_,P.integrable.const_mul (exp (W.radius M/W.τ^2) * C),?_⟩
  intro w hw y hy
  have ht := W.time_domain w.1
  have hp := W.hτ.1
  have hs := sq_pos_of_pos (W.time_pos w.1)
  have hr := P.rate_pos
  have hα := P.alpha_pos
  have hu := zero_le_one.trans (P.lower _ ht y hy)
  have hg := zero_le_one.trans (W.growth_lower w.1 hy)
  have hb : 0 ≤ W.radius M := (abs_nonneg _).trans (W.numerator_bound w hw y)
  have hn := div_le_div₀ hb ((le_abs_self _).trans (W.numerator_bound w hw y))
    (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le (W.time_mem w.1).1 2)
  have hl := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2)
    (show 0 ≤ P.rate+4*P.alpha by positivity)).trans W.large
  have he : W.E w y ≤ W.radius M / W.τ^2 + -(P.rate+4*P.alpha)*P.U (W.time w.1,y) := by
    change ((∑ i, w.2.1 i * W.A.test i (w.2.2,y)) - W.A.L * P.U (W.time w.1,y)) /
      (W.time w.1)^2 ≤ _
    rw [sub_div,neg_mul,← sub_eq_add_neg]
    refine sub_le_sub hn ((le_div_iff₀ hs).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hl hu]
  have he' := h _ ht _ hy 1 (by decide)
  rw [pow_one] at he'
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) hg).trans ?_
  rw [exp_add,mul_assoc,mul_assoc,mul_comm (exp (-(P.rate+4*P.alpha)*_))]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ he') (exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold growth
  linarith [abs_nonneg (P.Uy (W.time w.1,y)),abs_nonneg (P.Uyy (W.time w.1,y))]

theorem E_measurable (w : Parameter ι) : Measurable (W.E w) := by
  have hu := P.mU
  have ht (i : ι) := (W.family w.1).test i |>.continuous
  unfold E Stage.exponent
  fun_prop

theorem E_continuous {y : ℝ} (hy : y ∈ d.I) :
    Continuous (fun w : Parameter ι => W.E w y) := by
  have hu : Continuous (fun w : Parameter ι => P.U (W.time w.1,y)) :=
    (P.continuous P.U (by simp)).comp_continuous
      ((W.time_continuous.comp continuous_fst).prodMk continuous_const)
      (fun w => ⟨W.time_domain _,hy⟩)
  have ht := W.time_continuous
  have ht' (s : ℝ) : W.time s ≠ 0 := (W.time_pos s).ne'
  have hφ (i : ι) := (W.A.test i).continuous
  change Continuous (fun w : Parameter ι =>
    ((∑ i, w.2.1 i * W.A.test i (w.2.2,y)) - W.A.L * P.U (W.time w.1,y)) / (W.time w.1)^2)
  fun_prop (disch := simp [ht'])

theorem continuous_integral (g : Parameter ι → ℝ → ℝ)
    (hm : ∀ w, Measurable (g w)) (hc : ∀ y ∈ d.I, Continuous (fun w => g w y))
    (hb : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M →
      ∀ y ∈ d.I, ‖g w y‖ ≤ C * W.growth w.1 y) :
    Continuous (fun w => ∫ y, exp (W.E w y) * g w y ∂(volume.restrict d.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  let M := ‖w.2.1‖ + 1
  obtain ⟨C,hC,h⟩ := hb M (by unfold M; positivity)
  obtain ⟨G,hi,hg⟩ := W.uniform_majorant M
  refine continuousAt_of_dominated ?_ ?_ (hi.const_mul C) ?_
  · exact Eventually.of_forall fun v =>
      ((W.E_measurable v).exp.mul (hm v)).aestronglyMeasurable
  · have hh : ∀ᶠ u : Parameter ι in 𝓝 w, ‖u.2.1‖ < M :=
      ((continuous_fst.comp continuous_snd).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖w.2.1‖ < M by unfold M; linarith)))
    filter_upwards [hh] with u hu
    filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (h _ hu.le _ hy) (exp_pos _).le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg _ hu.le _ hy) hC
  · filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
    exact ((continuous_exp.comp (W.E_continuous hy)).mul (hc _ hy)).continuousAt

theorem partition_continuous : Continuous W.Z := by
  change Continuous (fun w => W.Z w)
  simpa only [Z,Stage.partition,E,mul_one] using W.continuous_integral (fun _ _ => 1)
    (fun _ => measurable_const) (fun _ _ => continuous_const)
    (fun _ _ => ⟨1,zero_le_one,fun w _ y hy => by simpa using W.growth_lower w.1 hy⟩)

end Band
end
end LSV.Calibration.V5
