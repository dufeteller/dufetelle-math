/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.PrescribedSignedExpectation
import Foundations.MeasureTheory.PrescribedInitialDensity

/-! Valuation of signed observations on any realization of the prescribed transition family. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
  {μ : Measure E} {ν : ι → Measure E} {Q : ι → Measure E} {P : Measure (ι → E)}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : ι → ι → Kernel E E}

open DufetelleMath.Analysis

local notation "H" => (Lp ℝ 2 μ)
local notation "Op" => (H →L[ℝ] H)

/-- A single realization yields the valuation of all bounded signed
histories. The interval propagators may be given by a parameterized family. -/
theorem IsL2KernelFlow.realized_marked_expectation {Ω : Type*} [MeasurableSpace Ω]
    {W : Measure Ω} [IsProbabilityMeasure W] {ev : Ω → ι → E} (hev : Measurable ev)
    {a : ι} {D : Type*} (hk : IsL2KernelFlow Q F K)
    (hl : HasTransitionLaw ν K (W.map ev)) (ha : ∀ t, a ≤ t)
    (hac : ∀ t, Q t ≪ μ)
    (hi : ∀ t, ∀ v : H, Integrable (fun z => v z) (Q t))
    (hp : ∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ F s t v z)
    (e : H) (he : ∀ᵐ z ∂μ, 0 ≤ e z)
    (h₀ : ν a = (Q a).withDensity (fun z => ENNReal.ofReal (e z))) (y : D)
    {n : ℕ} (d : Fin (n+1) → ι) (hd : Monotone d) (hd₀ : d 0 = a)
    (Z : Fin n → D → Op) (M : Fin n → Op)
    (hZ : ∀ i, Z i y = F (d i.castSucc) (d i.succ))
    (m : Fin n → E → ℝ) (hm : ∀ i, Measurable (m i))
    {N : Fin n → ℝ} (hb : ∀ i, ∀ᵐ z ∂μ, ‖m i z‖ ≤ N i)
    (hM : ∀ i, ∀ v : H, ∀ᵐ z ∂μ, M i v z = m i z * v z) :
    let steps := List.ofFn fun i => (Z i,M i)
    (∫ z, markedLinearPropagation steps y e z ∂Q (d (Fin.last n))) =
      ∫ ω, ∏ i : Fin n, m i (ev ω (d i.succ)) ∂W := by
  let : IsProbabilityMeasure (W.map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  obtain ⟨hc,hν⟩ := hk.consistent_of_initial_density hl ha he h₀
  have he' := representsSignedHistory_initial_density (hac a) he ((hl.marginal a).trans h₀)
  refine (hk.prescribed_marked_expectation hc hν hl hac hi hp e he' y d hd hd₀ Z M hZ m hm hb hM).trans ?_
  have hme : Measurable (fun ω : ι → E => ∏ i : Fin n, m i (ω (d i.succ))) :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply _)
  exact integral_map hev.aemeasurable hme.aestronglyMeasurable

end DufetelleMath.MeasureTheory
