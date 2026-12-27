/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ConditionalMultiplier
import LSV.CompletedConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A bounded positive multiplier measurable with respect to the
conditioning information multiplies the conditional variance by the same
factor. The calibrated ratio is unchanged, without a positive lower bound
or a differentiability assumption on the multiplier. -/
theorem conditional_variance_bounded_multiplier
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (V M H : Ω → ℝ) (hi : Integrable V μ)
    (hM : M =ᵐ[μ] μ[V | m]) (hMp : ∀ u, 0 < M u)
    (hH : StronglyMeasurable[m] H) (hHp : ∀ u, 0 < H u)
    (K : ℝ) (hb : ∀ u, |H u| ≤ K) :
    Integrable (fun u => H u * V u) μ ∧
    Integrable (fun u => H u * M u) μ ∧
    (fun u => H u * M u) =ᵐ[μ] μ[fun u => H u * V u | m] ∧
    (∀ u, 0 < H u * M u) ∧
    (∀ u, H u * V u / (H u * M u) = V u / M u) := by
  have hVi := hi.bdd_mul (hH.mono hm).aestronglyMeasurable (ae_of_all _ hb)
  obtain ⟨hprod, he⟩ :=
    conditional_moment_mul_of_integrable m (mΩ := mΩ) μ V M H hi hM
      (hH.aestronglyMeasurable (m := m) (m₀ := mΩ)) hVi
  exact ⟨hVi, hprod, he, fun u => mul_pos (hHp u) (hMp u),
    fun u => mul_div_mul_left (V u) (M u) (hHp u).ne'⟩

/-- In particular the multiplier may be any bounded positive Borel
function of the price; its regularity in the price is irrelevant. -/
theorem conditional_variance_bounded_price_multiplier
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X V M : Ω → ℝ) (hX : Measurable X) (hi : Integrable V μ)
    (hM : M =ᵐ[μ] μ[V | MeasurableSpace.comap X inferInstance])
    (hMp : ∀ u, 0 < M u)
    (h : ℝ → ℝ) (hh : Measurable h) (hhp : ∀ x, 0 < h x)
    (K : ℝ) (hb : ∀ x, |h x| ≤ K) :
    Integrable (fun u => h (X u) * V u) μ ∧
    Integrable (fun u => h (X u) * M u) μ ∧
    (fun u => h (X u) * M u) =ᵐ[μ]
      μ[fun u => h (X u) * V u | MeasurableSpace.comap X inferInstance] ∧
    (∀ u, 0 < h (X u) * M u) ∧
    (∀ u, h (X u) * V u / (h (X u) * M u) = V u / M u) :=
  conditional_variance_bounded_multiplier μ _ hX.comap_le V M (fun u => h (X u)) hi hM hMp
    (hh.comp (comap_measurable X)).stronglyMeasurable (fun u => hhp (X u))
    K (fun u => hb (X u))

end
end LSV
