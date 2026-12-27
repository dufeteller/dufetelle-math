/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedFourthObservable
import DufetelleMath.MathematicalFinance.CIRCoordinateCutoffs
import Foundations.MeasureTheory.MomentContinuity

/-! Fourth moments and continuous realizations of the physical coordinates. -/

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

variable {D : ℝ}

/-- The fourth moment estimate survives removal of the cutoffs. The projection
can be either of the two physical coordinates. -/
theorem HasCIRPerturbedHistoryGenerator.fourth_projection {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : HasCIRPerturbedHistoryGenerator ν rate α ξ hT c w p e P) (hD : 0 ≤ D)
    (hy : ∀ t : Θ, Integrable (fun ω => (1+|(ω t).2|)^4) P ∧
      (∫ ω, (1+|(ω t).2|)^4 ∂P) ≤ D)
    (hc₀ : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p)
    (π : State →L[ℝ] ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s t : Θ,
      (∫⁻ ω, ENNReal.ofReal (dist (π (ω s)) (π (ω t))^4) ∂P) ≤
        ENNReal.ofReal (B*(t.val-s.val)^2) := by
  obtain ⟨M,f,_,hf,ht,hm⟩ := exists_cirCoordinateCutoffs π
  obtain ⟨B,hB,h⟩ := hg.fourth_observable hD hy hc₀ hw hp₀ M
  have H (s t : Θ) (hst : s < t) :
      (∫⁻ ω, ENNReal.ofReal (dist (π (ω s)) (π (ω t))^4) ∂P) ≤
        ENNReal.ofReal (B*(t.val-s.val)^2) := by
    let F (n : ℕ) (ω : Ω) := ENNReal.ofReal ((f n (ω t)-f n (ω s))^4)
    have hF (n : ℕ) : Measurable (F n) := by
      have hv := (hf n).1.continuous.measurable
      exact (((hv.comp (measurable_pi_apply t)).sub
        (hv.comp (measurable_pi_apply s))).pow_const 4).ennreal_ofReal
    have hl (ω : Ω) : ENNReal.ofReal (dist (π (ω s)) (π (ω t))^4) =
        liminf (fun n => F n ω) atTop := by
      rw [dist_comm,Real.dist_eq,Even.pow_abs (by decide : Even 4)]
      exact (ENNReal.tendsto_ofReal (((ht (ω t)).sub (ht (ω s))).pow 4)).liminf_eq.symm
    rw [lintegral_congr hl]
    refine (lintegral_liminf_le hF).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (h (f n) (hf n) (hm n) s t hst)
  refine ⟨B,hB,fun s t => ?_⟩
  rcases lt_trichotomy s t with hst|rfl|hts
  · exact H s t hst
  · simp
  simp_rw [show ∀ ω : Ω, dist (π (ω s)) (π (ω t)) = dist (π (ω t)) (π (ω s)) from
    fun _ => dist_comm _ _,sub_sq_comm t.val s.val]
  exact H t s hts

/-- A continuous version for each projection with all one-time identifications
on the original probability space. -/
theorem HasCIRPerturbedHistoryGenerator.continuous_projection {P : Measure Ω} [IsProbabilityMeasure P]
    (hT₀ : 0 < T) (hg : HasCIRPerturbedHistoryGenerator ν rate α ξ hT c w p e P) (hD : 0 ≤ D)
    (hy : ∀ t : Θ, Integrable (fun ω => (1+|(ω t).2|)^4) P ∧
      (∫ ω, (1+|(ω t).2|)^4 ∂P) ≤ D)
    (hc₀ : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p)
    (π : State →L[ℝ] ℝ) :
    ∃ Y : Θ → Ω → ℝ, (∀ ω, Continuous (fun t => Y t ω)) ∧
      ∀ t : Θ, Measurable (Y t) ∧ Y t =ᵐ[P] fun ω => π (ω t) := by
  obtain ⟨B,hB,h⟩ := hg.fourth_projection hD hy hc₀ hw hp₀ π
  let X (t : ℝ) (ω : Ω) := π (ω (clampTimeInterval hT t))
  have hm (t : ℝ) (_ : t ∈ Icc 0 T) : Measurable (X t) :=
    π.continuous.measurable.comp (measurable_pi_apply _)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X t ω)^4) ∂P) ≤ ENNReal.ofReal (B*(t-s)^2) := by
    unfold X
    rw [clampTimeInterval_apply_of_mem hT hs,clampTimeInterval_apply_of_mem hT ht]
    exact h ⟨s,hs⟩ ⟨t,ht⟩
  obtain ⟨Y,hY,hy'⟩ := exists_continuous_modification_of_fourthMoment hT₀ X hm B hB he
  refine ⟨fun t => Y t.val,fun ω => continuousOn_iff_continuous_domRestrict.mp (hY ω),fun t => ?_⟩
  have hh := hy' t.val t.property
  unfold X at hh
  rw [clampTimeInterval_apply_of_mem hT t.property] at hh
  exact hh

end DufetelleMath.MathematicalFinance
