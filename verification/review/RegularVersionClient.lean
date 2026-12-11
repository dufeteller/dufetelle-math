import DufetelleMath.Probability

open MeasureTheory Lean Elab Command
open DufetelleMath.Probability

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The regular version client loaded LSV modules: {models.toList}"

-- A deterministic fallback at one preserves a lower bound that zero would violate.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (X : ℕ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) (hpos : ∀ᵐ u ∂μ, ∀ n, 1 ≤ X n u) :
    ∃ Y : ℕ → Ω → ℝ, StronglyAdapted (LSV.relativeCompletedFiltration μ ℱ) Y ∧
      (∀ u n, 1 ≤ Y n u) ∧ ∀ᵐ u ∂μ, ∀ n, Y n u = X n u :=
  exists_adapted_version_of_ae_path_property μ ℱ hX (fun f => ∀ n, 1 ≤ f n)
    hpos (fallback := fun _ => 1) (fun _ => le_rfl)

#check @progressivePrimitive_monotone
#check @exists_regular_progressive_primitive
#check @progressiveEnergy_adapted
#check @progressiveEnergy_continuous_monotone
