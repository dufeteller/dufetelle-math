import DufetelleMath.MeasureTheory

open MeasureTheory Lean Elab Command
open DufetelleMath.MeasureTheory
open scoped ContDiff

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The measure theory client loaded LSV modules: {models.toList}"

-- A point mass is singular with respect to Lebesgue measure.
example (K f : ℝ → ℝ) (x y : ℝ) :
    weightedConvolution (Measure.dirac y) K f x = K (x - y) * f y := by
  rw [weightedConvolution_apply, integral_dirac]

example (μ : Measure ℝ) {K f : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hf : Integrable f μ) (x : ℝ) :
    HasDerivAt (weightedConvolution μ K f) (weightedConvolution μ (deriv K) f x) x :=
  weightedConvolution_hasDerivAt hK hKc hf x

#check @weightedConvolution_slice_integrable
#check @weightedConvolution_contDiff
#check @weightedConvolution_integrable_mass
#check @weightedConvolution_joint_measurable

-- Order is preserved for a step kernel, even at its discontinuity.
example {μ : Measure ℝ} {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : f ≤ᵐ[μ] g) (x : ℝ) :
    weightedConvolution μ ((Set.Ici (0 : ℝ)).indicator (fun _ => 1)) f x ≤
      weightedConvolution μ ((Set.Ici (0 : ℝ)).indicator (fun _ => 1)) g x := by
  apply weightedConvolution_mono_weight (C := 1) (measurable_const.indicator measurableSet_Ici)
    ?_ ?_ hf hg hfg x
  · intro y
    by_cases hy : y ∈ Set.Ici (0 : ℝ) <;> simp [hy]
  · intro y
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) y

#check @weightedConvolution_nonneg
#check @weightedConvolution_const_mul_weight
#check @norm_weightedConvolution_le
