/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedCoordinateLaw

/-! Generator identities with an event at the initial date and a constant removed from the test. -/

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

/-- Use a single observation at s, and return a single integrand valid for every
intermediate duration. Only the test after subtracting the constant needs compact support. -/
theorem HasCIRPerturbedHistoryGenerator.initialEvent {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : HasCIRPerturbedHistoryGenerator ν rate α ξ hT c w p e P)
    (s : Θ) (h : ℝ) (hh : 0 ≤ h) (hs : s.val+h ≤ T)
    {B : Set State} (hB : MeasurableSet B) (f : State → ℝ) (k : ℝ)
    (hf : IsCIRGeneratorTest (fun z => f z - k)) :
    let R := P.restrict {ω | ω s ∈ B}
    let b := fun u => ∫ z, cirPerturbedSpatialGenerator ν rate α ξ c w p e
      (clampTimeInterval hT (s.val+u)) (fun z => f z - k) z ∂R.map X[hT,s,u]
    IntegrableOn b (Ioc 0 h) ∧ ∀ u ∈ Icc 0 h,
      (∫ ω, f (X[hT,s,u] ω) ∂R) - (∫ ω, f (X[hT,s,0] ω) ∂R) = ∫ r in Ioc 0 u, b r := by
  intro R b
  have H (u : ℝ) (hu : u ∈ Icc 0 h) : IntegrableOn b (Ioc 0 u) ∧
      (∫ z, f z - k ∂R.map X[hT,s,u]) - (∫ z, f z - k ∂R.map X[hT,s,0]) =
        ∫ r in Ioc 0 u, b r := by
    have hu' : s.val+u ∈ Icc 0 T := ⟨add_nonneg s.property.1 hu.1,
      (add_le_add_right hu.2 s.val).trans hs⟩
    have ht := hg (fun _ => B) (fun _ => hB) {s} ⟨s.val,s.property⟩ ⟨s.val+u,hu'⟩
      (by simp) (le_add_of_nonneg_right hu.1) _ hf
    simp only [Finset.mem_singleton,forall_eq,add_sub_cancel_left] at ht
    rw [clampTimeInterval_apply_of_mem hT hu',add_zero,clampTimeInterval_apply_of_mem hT s.property]
    exact ht
  have H' (u : ℝ) :
      (∫ z, f z - k ∂R.map X[hT,s,u]) =
        (∫ ω, f (X[hT,s,u] ω) ∂R) - ∫ _ : Ω, k ∂R := by
    have hm : Measurable X[hT,s,u] := measurable_pi_apply _
    obtain ⟨L,hL⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
    have hi : Integrable (fun ω => f (X[hT,s,u] ω) - k) R :=
      Integrable.of_bound (hf.1.continuous.measurable.comp hm).aestronglyMeasurable L
        (ae_of_all _ fun ω => hL _)
    have hi' : Integrable (fun ω => f (X[hT,s,u] ω)) R := by
      exact (hi.add (integrable_const k)).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
    rw [integral_map hm.aemeasurable hf.1.continuous.aestronglyMeasurable,
      integral_sub hi' (integrable_const k)]
  refine ⟨(H h (right_mem_Icc.mpr hh)).1,fun u hu => ?_⟩
  have he := (H u hu).2
  rw [H' u,H' 0,sub_sub_sub_cancel_right] at he
  exact he

end DufetelleMath.MathematicalFinance
