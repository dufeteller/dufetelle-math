/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedHistoryDrift
import DufetelleMath.MathematicalFinance.CIRPerturbedBarrier
import DufetelleMath.MathematicalFinance.CIRHistoryFactorPositive
import DufetelleMath.MathematicalFinance.CIRPerturbedRealizedPath

/-! The perturbed factor stays strictly positive on the full price horizon. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T ξ a : ℝ} {c : ℝ → ℝ → ℝ} {k : ℕ}
    {e : cirFactorDirections T × cirJointVarianceDirections T k × cirJointVarianceDirections T k}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Dr" => cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1)
local notation "Va" => cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)
local notation "ev" => (fun w : Traj => (w : Ω))

variable (hT : 0 ≤ T) (R : Measure (ContinuousMap (↥(Icc (0 : ℝ) T)) (ℝ × ℝ)))
  [IsProbabilityMeasure R]

theorem cirPerturbedHistoryFactorEstimate (hg : HasCIRPerturbedHistoryGenerator ν rate a ξ hT c w p e (R.map ev))
    (hp : ∀ t, ∀ᵐ w ∂R, 0 < (w t).2)
    (hc : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p)
    {b : ℝ}
    (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hG : ∀ (t : Θ) (y : ℝ), 0 ≤ y →
      Dr t y * deriv f y + Va t y / 2 * deriv (deriv f) y ≤ b)
    (I : Finset Θ) (s t : Θ) (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    (∫ w in {w : Traj | ∀ i ∈ I, f (w i).2 ≤ 1/2}, f (w t).2 ∂R) -
      (∫ w in {w : Traj | ∀ i ∈ I, f (w i).2 ≤ 1/2}, f (w s).2 ∂R) ≤ b*(t.val-s.val) := by
  have hm : Measurable ev := Measurable.of_eval fun i => ContinuousMap.measurable_eval i
  have hP : ∀ t, ∀ᵐ w ∂R.map ev, 0 < (w t).2 := fun t =>
    (ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const (measurable_pi_apply t).snd)).mpr
      (hp t)
  let _ : IsProbabilityMeasure (R.map ev) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance
  have hfm := hf.continuous.measurable
  rw [cirFactorHistoryLift R f hfm I t, cirFactorHistoryLift R f hfm I s]
  exact hg.factorDrift hP hc hw hp₀ hb hf cf hG (fun _ => {z | f z.2 ≤ 1/2})
    (fun _ => measurableSet_le (hfm.comp measurable_snd) measurable_const) I s t hs hst

/-- A continuous solution of the history equations with bounded scalar fields
and a positive factor at each deterministic date stays in the interior almost surely.
The initial law needs no inverse moments. -/
theorem cirPerturbedHistoryFactorPositive (hr : 0 < rate)
    {r δ : ℝ} (hball : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ) (he₀ : ‖e‖ ≤ δ)
    (hg : HasCIRPerturbedHistoryGenerator ν rate a ξ hT c w p e (R.map ev))
    (hp : ∀ t, ∀ᵐ w ∂R, 0 < (w t).2)
    (hc : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p) :
    ∀ᵐ w ∂R, ∀ t, 0 < (w t).2 := by
  obtain ⟨B,f,hB,hf,hl⟩ := hball.barrier hr
  let F (n : ℕ) (t : Θ) (w : Traj) := f n (w t).2
  let b (n : ℕ) := B/((n:ℝ)+1)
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
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B
  have hest := continuousBarrier R hT F hm hi
    (fun n t => (hp t).mono fun w hw => ((hf n).2.2.1 _ hw.le).1)
    (fun n w => (hf n).1.continuous.comp w.continuous.snd)
    b (fun n => by unfold b; positivity)
    (fun n => cirPerturbedHistoryFactorEstimate hT R hg hp hc hw hp₀ (by positivity)
      (hf n).1 (hf n).2.1 ((hf n).2.2.2.1 e he₀))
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

omit [IsProbabilityMeasure R] in
/-- A single full-measure event on which the factor stays strictly
positive for the continuous law used in pricing. -/
theorem IsCIRPerturbedRealizedPath.factorPositive {h : 0 < T} {Q : ℝ → ℝ → ℝ}
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]
    {F : Θ → ((cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate 0 false) : Type) →L[ℝ]
      (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate 0 false) : Type) →L[ℝ] ℝ) → Prop}
    (hr : 0 < rate) {r δ : ℝ}
    (hball : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ) (he₀ : ‖e‖ ≤ δ)
    (hc : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p)
    (hl : IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) h ξ a Q c w p e F R) :
    ∀ᵐ f ∂R, ∀ t, 0 < (f t).2 := by
  obtain ⟨_,_,_,_,_,_,hR,_,_,hac,_,hg⟩ := hl
  have hp (t : Θ) := cirFactorPositive_of_ac R ν rate (Q t.val) t (hac t)
  exact cirPerturbedHistoryFactorPositive h.le R hr hball he₀ hg hp hc hw hp₀

end DufetelleMath.MathematicalFinance
