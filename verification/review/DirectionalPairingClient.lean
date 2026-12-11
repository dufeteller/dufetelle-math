import DufetelleMath.Analysis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open DufetelleMath.Analysis
open Lean Elab Command MeasureTheory
open scoped ContDiff

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The directional pairing client loaded LSV modules: {models.toList}"

-- A constant field can be tested on the whole three-dimensional space.
example (v : Fin 3 → ℝ) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x v) = 0 := by
  let : (volume : Measure (Fin 3 → ℝ)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin 3)
  have he : (0 : ℝ) = -(∫ x, fderiv ℝ φ x v) := by
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_compactSupport
      (μ := volume) (p := fun _ => 1) contDiff_const hφ hc v
  exact neg_eq_zero.mp he.symm

-- The two derivatives move to the test in reverse order.
example {p φ : (Fin 3 → ℝ) → ℝ} (v w : Fin 3 → ℝ)
    (hp : ContDiff ℝ 1 p) (hpv : ContDiff ℝ 1 (fun x => fderiv ℝ p x v))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * fderiv ℝ (fun y => fderiv ℝ p y v) x w) =
        ∫ x, fderiv ℝ (fun y => fderiv ℝ φ y w) x v * p x := by
  let : (volume : Measure (Fin 3 → ℝ)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin 3)
  exact integral_mul_fderiv_fderiv_eq_of_compactSupport v w hp hpv hφ hc
