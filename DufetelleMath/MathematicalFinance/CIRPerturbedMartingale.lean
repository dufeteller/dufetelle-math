/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPlanarBound
import DufetelleMath.MathematicalFinance.CIRHistoryMartingale
import DufetelleMath.MathematicalFinance.CIRPerturbedCoordinateLaw

/-! Compact-test martingales of the perturbed physical field in the
natural filtration of the paths. -/

open Filter MeasureTheory ProbabilityTheory Set LSV
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

open private cirHistoryIntegral from DufetelleMath.MathematicalFinance.CIRHistoryMartingale

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T ξ a : ℝ} {c : ℝ → ℝ → ℝ} {k : ℕ}
    {e : cirFactorDirections T × cirJointVarianceDirections T k × cirJointVarianceDirections T k}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Ω))
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)

variable (hT : 0 ≤ T) (R : Measure (ContinuousMap (↥(Icc (0 : ℝ) T)) (ℝ × ℝ)))

variable [IsProbabilityMeasure R]

theorem HasCIRPerturbedHistoryGenerator.compensated
    (hg : HasCIRPerturbedHistoryGenerator ν rate a ξ hT c w p e (R.map ev))
    (h : IsCIRPerturbedFieldData c w p) {φ : State → ℝ} (hf : IsCIRGeneratorTest φ)
    (B : Θ → Set State) (hB : ∀ i, MeasurableSet (B i)) (I : Finset Θ) (s t : Θ)
    (hs : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    let S := R.restrict {w : Traj | ∀ i ∈ I, w i ∈ B i}
    let M := (cirPerturbedPlanarField hT ν rate a ξ e h).pathGeneratorCompensated φ T hT
    (∫ w, M t w ∂S) = ∫ w, M s w ∂S := by
  intro S M
  let G := (cirPerturbedPlanarField hT ν rate a ξ e h).generator φ
  have hm : Measurable G := (cirPerturbedPlanarField hT ν rate a ξ e h).generator_measurable φ hf.1
  obtain ⟨K,_,hK⟩ := cirPerturbedPlanarField_generator_bound hT ν rate a ξ e h hf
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
    simp only [G,cirPerturbedPlanarField_generator] at hu ⊢
    exact hu
  rw [he t,he s]
  linarith only [hd]

/-- Every compact smooth generator test yields a continuous martingale
in the natural filtration of the realized paths. -/
theorem HasCIRPerturbedHistoryGenerator.martingale
    (hg : HasCIRPerturbedHistoryGenerator ν rate a ξ hT c w p e (R.map ev))
    (h : IsCIRPerturbedFieldData c w p) {φ : State → ℝ} (hf : IsCIRGeneratorTest φ) :
    let M := (cirPerturbedPlanarField hT ν rate a ξ e h).pathGeneratorCompensated φ T hT
    Martingale M (planarNaturalPathFiltration T) R ∧
      ∀ w, Continuous (fun t => M t w) := by
  intro M
  let c := cirPerturbedPlanarField hT ν rate a ξ e h
  obtain ⟨K,hK,hb⟩ := cirPerturbedPlanarField_generator_bound hT ν rate a ξ e h hf
  have hbg : ∀ᵐ u ∂volume, ∀ z, ‖c.generator φ (u,z)‖ ≤ K := ae_of_all _ fun u z => hb _
  obtain ⟨D,hD⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hm := c.pathGeneratorCompensated_measurable φ hf.1 T hT
  refine ⟨planarMartingale_of_finite_history R M hm
    (c.pathGeneratorCompensated_past φ T hT) ?_
    (HasCIRPerturbedHistoryGenerator.compensated hT R hg h hf),
    c.pathGeneratorCompensated_continuous_time φ hf.1 K hK hbg T hT⟩
  intro t
  refine Integrable.of_bound (hm t).aestronglyMeasurable (2*D+T*K) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact c.pathGeneratorCompensated_bound φ D K hK
    (fun z => by simpa only [Real.norm_eq_abs] using hD z) hbg T hT t w

end DufetelleMath.MathematicalFinance
