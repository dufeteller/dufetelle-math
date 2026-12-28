/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHistoryFactorDrift
import DufetelleMath.MathematicalFinance.CIRFactorHistoryLift
import Foundations.Analysis.FactorBarrier
import Foundations.MeasureTheory.ContinuousBarrier

/-! Nonattainment of zero from the history identities on continuous paths. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T ξ : ℝ} {Q A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)
local notation "ev" => (fun w : Traj => (w : Ω))

variable (hT : 0 ≤ T) (R : Measure (ContinuousMap (↥(Icc (0 : ℝ) T)) (ℝ × ℝ)))
  [IsProbabilityMeasure R]

theorem cirHistoryFactorEstimate (hg : HasCIRHistoryGenerator ν rate ξ hT A C (R.map ev))
    (hp : ∀ t, ∀ᵐ w ∂R, 0 < (w t).2)
    {M N b : ℝ} (ha : ∀ t x, |A t x| ≤ M) (hc : ∀ t x, |C t x| ≤ N)
    (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hG : ∀ y, 0 ≤ y → (ν-rate*y)*deriv f y + y*deriv (deriv f) y ≤ b)
    (I : Finset Θ) (s t : Θ) (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    (∫ w in {w : Traj | ∀ i ∈ I, f (w i).2 ≤ 1/2}, f (w t).2 ∂R) -
      (∫ w in {w : Traj | ∀ i ∈ I, f (w i).2 ≤ 1/2}, f (w s).2 ∂R) ≤ ξ^2/2*b*(t.val-s.val) := by
  have hm : Measurable ev := Measurable.of_eval fun i => ContinuousMap.measurable_eval i
  have hP : ∀ t, ∀ᵐ w ∂R.map ev, 0 < (w t).2 := fun t =>
    (ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const (measurable_pi_apply t).snd)).mpr
      (hp t)
  let _ : IsProbabilityMeasure (R.map ev) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance
  have hfm := hf.continuous.measurable
  rw [cirFactorHistoryLift R f hfm I t, cirFactorHistoryLift R f hfm I s]
  exact hg.factorDrift hP ha hc hb hf cf hG (fun _ => {z | f z.2 ≤ 1/2})
    (fun _ => measurableSet_le (hfm.comp measurable_snd) measurable_const) I s t hs hst

/-- A continuous solution of the history equations with bounded price coefficients
and a positive factor at each deterministic date stays in the interior almost surely.
The initial law needs no inverse moments. -/
theorem cirHistoryFactorPositive (hν : 1 < ν) (hr : 0 < rate)
    (hg : HasCIRHistoryGenerator ν rate ξ hT A C (R.map ev))
    (hp : ∀ t, ∀ᵐ w ∂R, 0 < (w t).2)
    {M N : ℝ} (ha : ∀ t x, |A t x| ≤ M) (hc : ∀ t x, |C t x| ≤ N) :
    ∀ᵐ w ∂R, ∀ t, 0 < (w t).2 := by
  obtain ⟨B,f,hB,hf,hl⟩ := exists_factorBarrier hν hr
  let F (n : ℕ) (t : Θ) (w : Traj) := f n (w t).2
  let b (n : ℕ) := ξ^2/2*(B/((n:ℝ)+1))
  have hm (n : ℕ) (t : Θ) : Measurable (F n t) :=
    (hf n).1.continuous.measurable.comp (ContinuousMap.measurable_eval t).snd
  have hu (n : ℕ) (t : Θ) : ∀ᵐ w ∂R, ‖F n t w‖ ≤ 1 := by
    refine (hp t).mono fun w hw => ?_
    have h := (hf n).2.2.1 _ hw.le
    rw [Real.norm_of_nonneg (show 0 ≤ F n t w from h.1)]
    exact h.2
  have hi (n : ℕ) (t : Θ) : Integrable (F n t) R :=
    Integrable.of_bound (hm n t).aestronglyMeasurable 1 (hu n t)
  have he : Tendsto (fun n => ∫ w, F n start[hT] w ∂R) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ := R) (F := fun n => F n start[hT])
      (f := fun _ => (0:ℝ)) (fun _ => 1) (fun n => (hm n start[hT]).aestronglyMeasurable)
      (integrable_const _) (fun n => hu n start[hT]) ((hp start[hT]).mono fun w hw => hl _ hw)
    simpa only [integral_zero] using H
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).const_mul (ξ^2/2)
  have hest := continuousBarrier R hT F hm hi
    (fun n t => (hp t).mono fun w hw => ((hf n).2.2.1 _ hw.le).1)
    (fun n w => (hf n).1.continuous.comp w.continuous.snd)
    b (fun n => by unfold b; positivity)
    (fun n => cirHistoryFactorEstimate hT R hg hp ha hc (by positivity)
      (hf n).1 (hf n).2.1 (hf n).2.2.2.1)
    (by simpa only [zero_mul, add_zero] using he.add (hb.mul_const T))
  let _ : PreconnectedSpace (↥Θ) := Subtype.preconnectedSpace isPreconnected_Icc
  refine (hest.and (hp start[hT])).mono fun w hw t => ?_
  by_contra! hneg
  obtain ⟨s,hs⟩ := intermediate_value_univ t start[hT] w.continuous.snd
    (show (0:ℝ) ∈ Icc (w t).2 (w start[hT]).2 from ⟨hneg,hw.2.le⟩)
  obtain ⟨n,hn⟩ := hw.1 s
  change (w s).2 = 0 at hs
  change f n (w s).2 ≤ 1/2 at hn
  rw [hs] at hn
  exact (by norm_num : ¬ (1:ℝ) ≤ 1/2) ((hf n).2.2.2.2.trans hn)

end DufetelleMath.MathematicalFinance
