/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalSquareDensity

/-! A continuous physical probability curve and its space-time integrals. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "μ₀" => cirEnergyMeasure ν rate ((0 : ℤ) : ℝ) false

/-- Every date of the curve is represented by the same Markov kernel
from time to state. Time may be integrated against any finite measure. -/
def HasCIRSpaceTimeLaw (m : Θ → Measure Z) : Prop :=
  (∃ g : C(Θ,ProbabilityMeasure Z), ∀ t, (g t : Measure Z) = m t) ∧
  (∀ s, MeasurableSet s → Continuous (fun t => (m t s).toReal)) ∧
  (∀ k : ℕ, (∀ t, Integrable (fun z => |z.2| ^ k) (m t)) ∧
    Continuous (fun t => ∫ z, |z.2| ^ k ∂m t)) ∧
  ∃ K : Kernel Θ Z, IsMarkovKernel K ∧ (∀ t, K t = m t) ∧
    ∀ (σ : Measure Θ) [IsFiniteMeasure σ],
      (∀ k : ℕ, Integrable (fun z : Θ × Z => |z.2.2| ^ k) (σ ⊗ₘ K)) ∧
      ∀ (F : Θ × Z → ℝ) (B : ℝ), Measurable F →
        (∀ᵐ z ∂σ ⊗ₘ K, |F z| ≤ B * (1 + |z.2.2|)) → Integrable F (σ ⊗ₘ K)

include hν hr in
theorem hasCIRSpaceTimeLaw_of_squareDensity {m : Θ → Measure Z}
    (hw : HasContinuousSquareDensity μ₀ m) (hm : ∀ t, IsProbabilityMeasure (m t)) :
    HasCIRSpaceTimeLaw m := by
  let _ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr ((0 : ℤ) : ℝ) false
  refine ⟨⟨⟨fun t => ⟨m t,hm t⟩,hw.probability hm⟩,fun _ => rfl⟩,hw.measure,?_,?_⟩
  · exact fun k => hw.integral (memLp_cirLightFactorPower hν hr _ k)
  obtain ⟨K,hK,he⟩ := exists_cirPhysicalLawKernel m hm hw.measure
  refine ⟨K,hK,he,?_⟩
  have hw' : HasContinuousSquareDensity μ₀ (fun t => K t) := (funext he).symm ▸ hw
  intro σ hσ
  have hf := hw'.integral (memLp_cirLightFactorAbs hν hr _)
  refine ⟨?_,integrable_cirPhysicalLawKernel_of_bound σ K hf.2 hf.1⟩
  intro k
  have hi := hw'.integral (memLp_cirLightFactorPower hν hr _ k)
  have hc : Continuous (fun z : Θ × Z => |z.2.2| ^ k) := continuous_snd.snd.abs.pow k
  refine (Measure.integrable_compProd_iff hc.aestronglyMeasurable).mpr ⟨ae_of_all _ hi.1,?_⟩
  simpa only [Real.norm_eq_abs,abs_pow,abs_abs] using
    (hi.2.integrable_of_hasCompactSupport (μ := σ) (HasCompactSupport.of_compactSpace _))

end DufetelleMath.MathematicalFinance
