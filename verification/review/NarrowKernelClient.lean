import DufetelleMath.Probability

open MeasureTheory ProbabilityTheory Lean Elab Command
open DufetelleMath.Probability

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The narrow kernel client loaded LSV modules: {models.toList}"

-- Narrow continuity supplies measurable evaluations even on singletons.
example (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (y : ℝ) :
    Measurable (fun x => (q x : Measure ℝ) {y}) :=
  narrowContinuous_evaluation_measurable q hq {y} (measurableSet_singleton y)

example (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) :
    IsMarkovKernel (narrowContinuousKernel q hq) := inferInstance

#check @narrowContinuous_toMeasure_measurable
