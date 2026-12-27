/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-!
# Independence from characteristic functions on events

Characteristic functions of the pushforward laws on events in a
sub-sigma-algebra determine both the marginal law and independence.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

set_option autoImplicit false

namespace LSV

variable {Ω E : Type*} [MeasurableSpace E]

/-- A fixed target law on every event of a sub-sigma-algebra, after
multiplication by the mass of the event, gives independence and the marginal law. -/
theorem hasLaw_indep_of_restricted_maps (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure E)
    (X : Ω → E) (hX : Measurable X)
    (hr : ∀ A, MeasurableSet[m] A → (μ.restrict A).map X = μ A • ν) :
    HasLaw X ν μ ∧ Indep m (MeasurableSpace.comap X (inferInstance : MeasurableSpace E)) μ := by
  have hlaw : μ.map X = ν := by simpa using hr univ MeasurableSet.univ
  refine ⟨⟨hX.aemeasurable, hlaw⟩, ?_⟩
  apply (Indep_iff _ _ μ).mpr
  intro A B hA hB
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have he := congrArg (fun κ : Measure E => κ D) (hr A hA)
  rw [Measure.map_apply hX hD, Measure.restrict_apply (hX hD), Measure.smul_apply] at he
  have hp : μ (X ⁻¹' D) = ν D := by rw [← hlaw, Measure.map_apply hX hD]
  simpa only [inter_comm, smul_eq_mul, hp] using he

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [BorelSpace E]

/-- The characteristic function on one restricted event determines its
pushforward as a multiple of the target law. -/
theorem restricted_map_eq_smul_of_charFun [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (X : Ω → E) (A : Set Ω)
    (h : ∀ t, charFun ((μ.restrict A).map X) t = (μ A).toReal • charFun ν t) :
    (μ.restrict A).map X = μ A • ν := by
  have : IsFiniteMeasure (μ A • ν) := ⟨by simp [measure_lt_top]⟩
  apply Measure.ext_of_charFun
  funext t
  rw [h t, charFun_apply (μ := μ A • ν), integral_smul_measure, ← charFun_apply]

/-- Factorization of the characteristic function on every event of a
sub-sigma-algebra yields the target law and independence from that
sigma-algebra. The law may be any probability law on the Hilbert space. -/
theorem hasLaw_indep_of_restricted_charFun (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure E) [IsProbabilityMeasure ν]
    (X : Ω → E) (hX : Measurable X)
    (h : ∀ A, MeasurableSet[m] A → ∀ t,
      charFun ((μ.restrict A).map X) t = (μ A).toReal • charFun ν t) :
    HasLaw X ν μ ∧ Indep m (MeasurableSpace.comap X (inferInstance : MeasurableSpace E)) μ := by
  exact hasLaw_indep_of_restricted_maps m μ ν X hX
    (fun A hA => restricted_map_eq_smul_of_charFun μ ν X A (h A hA))

end LSV
