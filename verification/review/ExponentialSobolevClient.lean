import DufetelleMath.Analysis

open MeasureTheory Set Lean Elab Command
open DufetelleMath.Analysis

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The analysis client loaded LSV modules: {models.toList}"

-- The boundary argument uses local integrability of the fields and of H/y.
example (H G : ℝ × ℝ → ℝ) (hm : Measurable H)
    (hH : LocallyIntegrable H volume) (hG : LocallyIntegrable G volume)
    (hBorder : LocallyIntegrable (fun z => H z / z.2) volume)
    (h0 : ∀ z, z.2 ≤ 0 → H z = 0) (hG0 : ∀ z, z.2 ≤ 0 → G z = 0)
    (v : ℝ × ℝ) (hw : ∀ (φ : LSV.smoothCompactTests) (ε : ℝ), 0 < ε →
      (∀ z : ℝ × ℝ, z.2 < ε → φ z = 0) →
      (∫ z, G z * φ z) = -(∫ z, H z * LSV.smoothTestDerivative v φ z)) :
    LSV.HasWeakDirectionalDerivative H G v :=
  extend_positive_weak_derivative H G hm hH hG hBorder h0 hG0 v hw

#check @expRoot_measurable
#check @expRoot_nonpos
#check @expRoot_lp
#check @exp_root_weak_derivatives
