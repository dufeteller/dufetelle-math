/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenUniqueness
import DufetelleMath.MathematicalFinance.CIRFrozenSolution
import LSV.StrongExistence.PeriodicClassicalSuperposition

/-! Weak solutions of the prescribed triangular SDE have the calibrated path law. -/

open Filter MeasureTheory ProbabilityTheory Set LSV
open LSV.HestonPreparation LSV.PositiveFactor.Scaffold
open scoped NNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

local notation "State" => (ℝ × ℝ)
local notation "SpTime" => (ℝ × State)
variable {ν rate ξ T : ℝ} {A C : ℝ → ℝ → ℝ} {a ρ : ℝ × ℝ → ℝ}

open LSV.ClassicalCalibratedPeriodicSolution

/-- Only the horizon of the stochastic integral framework is used.
The variance, correlation and CIR coefficients are passed explicitly. -/
abbrev CIRFrozenSolution (hT : 0 ≤ T) (ν rate ξ : ℝ) (a ρ : ℝ × ℝ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Path T) :=
  (horizonRecord T).TriangularCorrelatedSolution hT (Ioi 0) a (fun _ => 1)
    (fun z => ξ^2/2*(ν-rate*z.2)) (fun z => ξ*Real.sqrt z.2)
    (fun z => z.2.2) (fun z => ρ (z.1,z.2.1)) μ X

/-- The probability law itself supports the two correlated Brownian motions,
the continuous stochastic integrals and both original equations. -/
structure IsCIRFrozenLaw (hT : 0 < T) (ν rate ξ : ℝ) (A C : ℝ → ℝ → ℝ)
    (a ρ : ℝ × ℝ → ℝ) (μ₀ : Measure State) (R : Measure (Path T)) : Prop where
  shape : 1 < ν
  rate_pos : 0 < rate
  volatility : 0 < ξ
  coefficients : IsCIRFrozenField ν rate ξ A C a ρ
  probability : IsProbabilityMeasure R
  initial : R.map (fun w => w ⟨0,le_rfl,hT.le⟩) = μ₀
  canonical : Nonempty (CIRFrozenSolution hT.le ν rate ξ a ρ R id)

theorem IsCIRFrozenField.law (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hT : 0 < T)
    (h : IsCIRFrozenField ν rate ξ A C a ρ)
    {m : Icc (0 : ℝ) T → Measure State} (hm : HasCIRSpaceTimeLaw m)
    {R : Measure (Path T)} (hR : IsCIRInteriorLaw hT.le ξ ν rate A C R)
    (he : ∀ t, R.map (fun w => w t) = m t) :
    IsCIRFrozenLaw hT ν rate ξ A C a ρ (m ⟨0,le_rfl,hT.le⟩) R :=
  ⟨hν,hr,hξ,h,hR.1,he _,h.solution (d := horizonRecord T) hT hξ hm hR he⟩

/-- The competing solution may be given on any probability space. No marginal
condition after time zero or calibration identity is imposed on it. -/
theorem IsCIRFrozenLaw.unique {hT : 0 < T} {μ₀ : Measure State} {R : Measure (Path T)}
    (h : IsCIRFrozenLaw hT ν rate ξ A C a ρ μ₀ R)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Path T} (S : CIRFrozenSolution hT.le ν rate ξ a ρ μ X)
    (hi : μ.map (fun w => X w ⟨0,le_rfl,hT.le⟩) = μ₀) :
    μ.map X = R := by
  let : IsProbabilityMeasure R := h.probability
  have hf := h.coefficients
  obtain ⟨m,hm,hl⟩ := hf.lower
  obtain ⟨M,hu⟩ := hf.bounded
  obtain ⟨r,hr,hr₁,hb⟩ := hf.strict
  obtain ⟨L,K,hL⟩ := hf.regular
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hi' : IdentDistrib (fun w => X w t₀) (fun w : Path T => w t₀) μ R :=
    ⟨((S.adapted t₀).mono (S.filtration.le _) le_rfl).aemeasurable,
      (ContinuousMap.measurable_eval _).aemeasurable,hi.trans h.initial.symm⟩
  have hd := cirFrozenUniqueness (d := horizonRecord T) hT h.shape h.rate_pos h.volatility
    (M := M) (La := L) (Lρ := K) a ρ hf.measurable hf.correlation hm
    (fun _ _ _ => ⟨hl _,hu _⟩) hr hr₁ (fun _ _ _ => hb _)
    (fun _ _ => (hL _).1) (fun _ _ => (hL _).2) S h.canonical.some hi'
  exact hd.map_eq.trans Measure.map_id

end DufetelleMath.MathematicalFinance
