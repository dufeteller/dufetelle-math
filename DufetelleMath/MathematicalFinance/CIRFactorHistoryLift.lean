/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProbabilityReference
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Factor histories and fixed-time positivity on the continuous realization. -/

open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "Ω" => (Θ → State)

variable (R : Measure (ContinuousMap (↥(Icc (0 : ℝ) T)) (ℝ × ℝ)))

/-- Restricting the continuous law by finitely many factor tests and then
evaluating the factor gives the corresponding restricted marginal integral. -/
theorem cirFactorHistoryLift (f : ℝ → ℝ) (hf : Measurable f) (I : Finset Θ) (t : Θ) :
    (∫ ω in {ω : Traj | ∀ i ∈ I, f (ω i).2 ≤ 1/2}, f (ω t).2 ∂R) =
      ∫ z, f z.2 ∂((R.map (fun ω : Traj => (ω : Ω))).restrict
        {ω : Ω | ∀ i ∈ I, f (ω i).2 ≤ 1/2}).map (fun ω => ω t) := by
  have hc : Measurable (fun ω : Traj => (ω : Ω)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i
  have hm (i : Θ) : Measurable (fun ω : Ω => f (ω i).2) :=
    hf.comp (measurable_pi_apply i).snd
  have hs : MeasurableSet {ω : Ω | ∀ i ∈ I, f (ω i).2 ≤ 1/2} := by
    simp only [ofPred_forall]
    exact I.measurableSet_biInter fun i _ => measurableSet_le (hm i) measurable_const
  have hz : Measurable (fun z : State => f z.2) := hf.comp measurable_snd
  rw [integral_map (measurable_pi_apply t).aemeasurable hz.aestronglyMeasurable]
  exact (setIntegral_map hs (hm t).aestronglyMeasurable hc.aemeasurable).symm

/-- At each fixed date, absolute continuity with respect to the price-gamma
reference excludes zero and negative factors on the continuous realization. -/
theorem cirFactorPositive_of_ac (ν rate : ℝ) (q : ℝ → ℝ) (t : Θ)
    (h : (R.map (fun ω : Traj => (ω : Ω))).map (fun ω => ω t) ≪ cirPriceGammaLaw ν rate q) :
    ∀ᵐ ω ∂R, 0 < (ω t).2 := by
  have hc : Measurable (fun ω : Traj => (ω : Ω)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i
  have hfin : SFinite (gammaMeasure ν rate) := by unfold gammaMeasure; infer_instance
  have hnull : NullSingletonClass (gammaMeasure ν rate) := by unfold gammaMeasure; infer_instance
  have hg : ∀ᵐ y ∂gammaMeasure ν rate, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, (gammaMeasure ν rate).ae_ne (0 : ℝ)]
      with y hy hn
    exact lt_of_le_of_ne hy hn.symm
  have hp : ∀ᵐ z ∂cirPriceGammaLaw ν rate q, 0 < z.2 := by
    unfold cirPriceGammaLaw
    exact Measure.quasiMeasurePreserving_snd.ae hg
  exact ae_of_ae_map hc.aemeasurable
    (ae_of_ae_map (measurable_pi_apply t).aemeasurable (h.ae_le hp))

end DufetelleMath.MathematicalFinance
