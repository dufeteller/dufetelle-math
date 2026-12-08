import DufetelleMath.Probability

open MeasureTheory Lean Elab Command
open DufetelleMath.Probability

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The probability client loaded LSV modules: {models.toList}"

-- Only the weighted increment needs to be integrable, even on an s-finite filtration.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {H : Ω → ℝ}
    (hH : AEStronglyMeasurable[ℱ 0] H μ)
    (hi : Integrable (fun u => H u * (M 1 u - M 0 u)) μ) :
    (∫ u, H u * (M 1 u - M 0 u) ∂μ) = 0 :=
  martingale_integrable_past_increment_integral_zero hM (Nat.zero_le 1) hH hi

#check @martingale_integrable_past_setIncrement_zero
#check @progressivePrimitive_adapted
#check @progressiveRealExtension_measurable
