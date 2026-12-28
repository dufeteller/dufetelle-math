/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHistoryGenerator
import DufetelleMath.MathematicalFinance.CIRHistoryFubini
import DufetelleMath.MathematicalFinance.CIRPlanarField
import DufetelleMath.MathematicalFinance.CIRPlanarFiniteHistory
import LSV.PlanarBorelGeneratorMartingale

/-! Compact-test martingales of the physical law in the natural filtration. -/

open Filter MeasureTheory ProbabilityTheory Set LSV
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T ξ : ℝ} {A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Ω))
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)

variable (hT : 0 ≤ T) (R : Measure (ContinuousMap (↥(Icc (0 : ℝ) T)) (ℝ × ℝ)))

private theorem cirHistoryIntegral (B : Θ → Set State) (hB : ∀ i, MeasurableSet (B i))
    (I : Finset Θ) (t : Θ) (f : State → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂((R.map ev).restrict {w | ∀ i ∈ I, w i ∈ B i}).map (fun w => w t)) =
      ∫ w in {w : Traj | ∀ i ∈ I, w i ∈ B i}, f (w t) ∂R := by
  have hc : Measurable ev := Measurable.of_eval fun i => ContinuousMap.measurable_eval i
  have hs : MeasurableSet {w : Ω | ∀ i ∈ I, w i ∈ B i} := by
    simp only [ofPred_forall]
    exact I.measurableSet_biInter fun i _ => (measurable_pi_apply i) (hB i)
  rw [integral_map (measurable_pi_apply t).aemeasurable hf.aestronglyMeasurable]
  exact setIntegral_map hs (hf.comp (measurable_pi_apply t)).aestronglyMeasurable hc.aemeasurable

variable [IsProbabilityMeasure R]

theorem HasCIRHistoryGenerator.compensated
    (hg : HasCIRHistoryGenerator ν rate ξ hT A C (R.map ev))
    (h : IsCIRBoundedField A C) {φ : State → ℝ} (hf : IsCIRGeneratorTest φ)
    (B : Θ → Set State) (hB : ∀ i, MeasurableSet (B i)) (I : Finset Θ) (s t : Θ)
    (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    let S := R.restrict {w : Traj | ∀ i ∈ I, w i ∈ B i}
    let M := (cirPlanarField ν rate ξ h).pathGeneratorCompensated φ T hT
    (∫ w, M t w ∂S) = ∫ w, M s w ∂S := by
  intro S M
  let G := (cirPlanarField ν rate ξ h).generator φ
  have hm : Measurable G := (cirPlanarField ν rate ξ h).generator_measurable φ hf.1
  obtain ⟨K,_,hK⟩ := cirPlanarField_generator_bound ν rate ξ h hf
  let L := planarPathCoefficientIntegral G T hT
  have hi (u : Θ) : Integrable (L u.val) S := cirHistoryPrimitive_integrable hT S G hm hK u.val
  obtain ⟨D,hD⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hj (u : Θ) : Integrable (fun w : Traj => φ (w u)) S :=
    Integrable.of_bound (hf.1.continuous.measurable.comp
      (ContinuousMap.measurable_eval u)).aestronglyMeasurable D (ae_of_all _ fun w => hD _)
  have he (u : Θ) : (∫ w, M u w ∂S) =
      (∫ w, φ (w u) ∂S) - (∫ w, φ (w start[hT]) ∂S) - ∫ w, L u.val w ∂S := by
    exact (integral_sub ((hj u).sub (hj start[hT])) (hi u)).trans
      (congrArg (fun x => x - ∫ w, L u.val w ∂S) (integral_sub (hj u) (hj start[hT])))
  have hd : (∫ w, φ (w t) ∂S) - (∫ w, φ (w s) ∂S) =
      (∫ w, L t.val w ∂S) - ∫ w, L s.val w ∂S := by
    have H := (hg B hB I s t hs hst φ hf).2
    rw [cirHistoryIntegral R B hB I t φ hf.1.continuous.measurable,
      cirHistoryIntegral R B hB I s φ hf.1.continuous.measurable] at H
    refine H.trans (Eq.trans ?_ (cirHistoryFubini hT S G hm hK s t hst).symm)
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    let v := clampTimeInterval hT (s.val+u)
    have hgm : Measurable (fun z => G (s.val+u,z)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have hu := cirHistoryIntegral R B hB I v (fun z => G (s.val+u,z)) hgm
    simp only [G,cirPlanarField_generator] at hu ⊢
    exact hu
  rw [he t,he s]
  linarith only [hd]

/-- Every compact smooth generator test yields a continuous martingale
in the natural filtration of the realized paths. -/
theorem HasCIRHistoryGenerator.martingale
    (hg : HasCIRHistoryGenerator ν rate ξ hT A C (R.map ev))
    (h : IsCIRBoundedField A C) {φ : State → ℝ} (hf : IsCIRGeneratorTest φ) :
    let M := (cirPlanarField ν rate ξ h).pathGeneratorCompensated φ T hT
    Martingale M (planarNaturalPathFiltration T) R ∧
      ∀ w, Continuous (fun t => M t w) := by
  intro M
  let c := cirPlanarField ν rate ξ h
  obtain ⟨K,hK,hb⟩ := cirPlanarField_generator_bound ν rate ξ h hf
  have hbg : ∀ᵐ u ∂volume, ∀ z, ‖c.generator φ (u,z)‖ ≤ K := ae_of_all _ fun u z => hb _
  obtain ⟨D,hD⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hm := c.pathGeneratorCompensated_measurable φ hf.1 T hT
  refine ⟨planarMartingale_of_finite_history R M hm
    (c.pathGeneratorCompensated_past φ T hT) ?_
    (HasCIRHistoryGenerator.compensated hT R hg h hf),
    c.pathGeneratorCompensated_continuous_time φ hf.1 K hK hbg T hT⟩
  intro t
  refine Integrable.of_bound (hm t).aestronglyMeasurable (2*D+T*K) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact c.pathGeneratorCompensated_bound φ D K hK
    (fun z => by simpa only [Real.norm_eq_abs] using hD z) hbg T hT t w

end DufetelleMath.MathematicalFinance
