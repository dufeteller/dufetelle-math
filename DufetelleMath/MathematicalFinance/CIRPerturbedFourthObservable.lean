/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.FourthEventEstimate
import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorInitialEvent
import DufetelleMath.MathematicalFinance.CIRPerturbedFourthGeneratorBound

/-! Fourth moments of increments of compact smooth observables. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
variable {ν rate T ξ α : ℝ} {c : ℝ → ℝ → ℝ} {n : ℕ}
variable {e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "X[" h "," s "," u "]" => (fun ω : Ω => ω (clampTimeInterval h ((s : Θ).val+u)))
variable {hT : 0 ≤ T}

private theorem fourth_generator_integral_le {R : Measure Ω} [IsFiniteMeasure R]
    (t : Θ) (F G : State → ℝ) (c d : ℝ)
    (hf : IsCIRGeneratorTest (fun z => F z - c)) (hg : Integrable G (R.map (fun ω => ω t)))
    (hy : Integrable (fun ω : Ω => (1+|(ω t).2|)^4) R)
    {h : ℝ} (hb : ∀ z, G z ≤ F z / (2*h) + d*(1+|z.2|)^4) :
    (∫ z, G z ∂R.map (fun ω => ω t)) ≤
      (∫ ω, F (ω t) ∂R) / (2*h) + d*(∫ ω, (1+|(ω t).2|)^4 ∂R) := by
  have hm : Measurable (fun ω : Ω => ω t) := measurable_pi_apply t
  have hi {φ : State → ℝ} (h₁ : Continuous φ) (h₂ : HasCompactSupport φ) :
      Integrable (fun ω => φ (ω t)) R := by
    obtain ⟨L,hL⟩ := h₂.exists_bound_of_continuous h₁
    exact Integrable.of_bound (h₁.measurable.comp hm).aestronglyMeasurable L (ae_of_all _ fun _ => hL _)
  have hF : Integrable (fun ω => F (ω t)) R :=
    ((hi hf.1.continuous hf.2).add (integrable_const c)).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,
    ← integral_div,← integral_const_mul,← integral_add (hF.div_const _) (hy.const_mul d)]
  exact integral_mono (hg.comp_measurable hm) ((hF.div_const _).add (hy.const_mul d)) fun ω => hb (ω t)

/-- The coefficient and factor moment bounds are common to the family of
tests. In particular no common bound on the values of the tests is needed. -/
theorem HasCIRPerturbedHistoryGenerator.fourth_observable {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : HasCIRPerturbedHistoryGenerator ν rate α ξ hT c w p e P)
    {D : ℝ} (hD : 0 ≤ D)
    (hy : ∀ t : Θ, Integrable (fun ω => (1+|(ω t).2|)^4) P ∧
      (∫ ω, (1+|(ω t).2|)^4 ∂P) ≤ D)
    (hc₀ : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : State → ℝ, IsCIRGeneratorTest f →
      (∀ z, |cirPricePartial f z| ≤ M ∧ |cirFactorPartial f z| ≤ M ∧
        |cirPricePartial (cirPricePartial f) z| ≤ M ∧
        |cirFactorPartial (cirPricePartial f) z| ≤ M ∧
        |cirFactorPartial (cirFactorPartial f) z| ≤ M) →
      ∀ s t : Θ, s < t →
        (∫⁻ ω, ENNReal.ofReal ((f (ω t)-f (ω s))^4) ∂P) ≤
          ENNReal.ofReal (B*(t.val-s.val)^2) := by
  obtain ⟨K,hK,hb⟩ := exists_cirPerturbedFourthGeneratorBound ν rate α ξ M e hc₀ hw hp₀
  refine ⟨2*(K*D),by positivity,?_⟩
  intro f hf hm s t hst
  let h := t.val - s.val
  have hh : 0 < h := sub_pos.mpr hst
  have ht : h ≤ T := (sub_le_self _ s.property.1).trans t.property.2
  have hs : s.val+h ≤ T := by unfold h; rw [add_sub_cancel]; exact t.property.2
  have hc : clampTimeInterval hT (s.val+h) = t := by
    unfold h
    rw [add_sub_cancel,clampTimeInterval_apply_of_mem hT t.property]
  have hcl : clampTimeInterval hT (s.val+0) = s := by
    rw [add_zero,clampTimeInterval_apply_of_mem hT s.property]
  let X := fun u : ℝ => X[hT,s,u]
  let Y := fun (u : ℝ) (ω : Ω) => (1+|(X u ω).2|)^4
  have hX (u : ℝ) (_ : u ∈ Icc 0 h) : Measurable (X u) := measurable_pi_apply _
  have hY (u : ℝ) (_ : u ∈ Ioc 0 h) : Integrable (Y u) P ∧ (∫ ω, Y u ω ∂P) ≤ D := hy _
  obtain ⟨L,hL⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have he : (∫⁻ ω, ENNReal.ofReal ((f (X h ω)-f (X 0 ω))^4) ∂P) ≤
      ENNReal.ofReal (2*(K*D)*h^2) := by
    refine fourth_estimate_of_event_bounds hh ((norm_nonneg _).trans (hL 0)) hK hD
      hX hf.1.continuous.measurable hL hY ?_
    intro U hU a m
    let R := P.restrict {ω | ω s ∈ U}
    let F (z : State) := (f z-a)^4
    have hF := (hb f hf hm a).1
    have hG := hg.initialEvent s h hh.le hs hU F (a^4) hF
    have hd : P.restrict (X 0 ⁻¹' U) = R := by
      unfold X R
      rw [hcl]
      rfl
    refine ⟨_,hG.1,?_,?_⟩
    · intro u hu
      unfold m
      rw [hd]
      exact hG.2 u hu
    intro u hu
    let i := clampTimeInterval hT (s.val+u)
    have hme : Measurable (fun ω : Ω => ω i) := measurable_pi_apply _
    have hi : Integrable Prod.snd (R.map (fun ω => ω i)) := by
      refine (integrable_map_measure measurable_snd.aestronglyMeasurable hme.aemeasurable).mpr ?_
      refine ((hy i).1.integrableOn (s := {ω | ω s ∈ U})).mono'
        (measurable_snd.comp hme).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs,Function.comp_apply]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (by
          simpa only [pow_one] using pow_le_pow_right₀
            (le_add_of_nonneg_right (abs_nonneg ((ω i).2)) : (1 : ℝ) ≤ 1 + |(ω i).2|)
            (by decide : 1 ≤ (4 : ℕ)))
    have hgen := cirPerturbedGenerator_integrable ν rate α ξ e hc₀ hw hp₀ i hi hF
    unfold m
    rw [hd]
    exact fourth_generator_integral_le (R := R) i F _
      (a^4) (K*h) hF hgen (hY u hu).1.integrableOn
      ((hb f hf hm a).2 i h hh ht)
  unfold X at he
  rw [hc,hcl] at he
  exact he

end DufetelleMath.MathematicalFinance
