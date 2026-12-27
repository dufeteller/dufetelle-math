/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.CharacteristicIndependence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Tested characteristic identities determine the law even after restricting
to an event in the past. This statement also handles events of probability zero. -/
theorem gaussian_restricted_law_of_tested_characteristic {Ω : Type*}
    (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m≤m0) (X : Ω → ℝ) (hX : Measurable X)
    (v : ℝ≥0)
    (htest : ∀ (θ : ℝ) (H : Ω → ℂ), StronglyMeasurable[m] H →
      ∀ C : ℝ,0≤C → (∀ ω,‖H ω‖≤C) →
      (∫ ω,Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω ∂μ)=
        Complex.exp (-((θ^2*(v:ℝ)/2:ℝ):ℂ))*(∫ ω,H ω ∂μ))
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    (μ.restrict A).map X=μ A • gaussianReal 0 v := by
  letI : MeasurableSpace Ω := m0
  have hA0 : MeasurableSet A := hm A hA
  let H : Ω → ℂ := A.indicator (fun _ => 1)
  have hH : StronglyMeasurable[m] H := stronglyMeasurable_const.indicator hA
  have hb (ω) : ‖H ω‖≤1 := by
    dsimp [H]
    by_cases hω : ω∈A <;> simp [hω]
  have hHint : (∫ ω,H ω ∂μ)=((μ A).toReal:ℂ) := by
    rw [show H=A.indicator (fun _ => (1:ℂ)) from rfl,integral_indicator hA0]
    simp [measureReal_def]
  apply restricted_map_eq_smul_of_charFun μ (gaussianReal 0 v) X A
  intro θ
  have he := htest θ H hH 1 (by norm_num) hb
  have heq : (fun ω => Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω)=
      A.indicator (fun ω => Complex.exp (Complex.I*(θ*X ω:ℝ))) := by
    funext ω
    by_cases hω : ω∈A <;> simp [H,hω]
  rw [heq,integral_indicator hA0,hHint] at he
  calc
    charFun ((μ.restrict A).map X) θ =
        ∫ ω,Complex.exp (Complex.I*(θ*X ω:ℝ)) ∂μ.restrict A := by
      rw [charFun_apply_real,integral_map hX.aemeasurable (by fun_prop)]
      congr 1
      funext ω
      congr 1
      push_cast
      ring
    _ = Complex.exp (-((θ^2*(v:ℝ)/2:ℝ):ℂ))*((μ A).toReal:ℂ) := he
    _ = (μ A).toReal • charFun (gaussianReal 0 v) θ := by
      rw [charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.real_smul]
      have he : -((θ^2*(v:ℝ)/2:ℝ):ℂ) = -(v:ℂ)*(θ:ℂ)^2/2 := by push_cast; ring
      rw [he]
      ring

/-- The same characteristic identities yield both the Gaussian law and
independence from the entire past sigma-algebra, not only from individual
coordinates of the process. -/
theorem gaussian_independent_of_tested_characteristic {Ω : Type*}
    (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m≤m0) (X : Ω → ℝ) (hX : Measurable X)
    (v : ℝ≥0)
    (htest : ∀ (θ : ℝ) (H : Ω → ℂ), StronglyMeasurable[m] H →
      ∀ C : ℝ,0≤C → (∀ ω,‖H ω‖≤C) →
      (∫ ω,Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω ∂μ)=
        Complex.exp (-((θ^2*(v:ℝ)/2:ℝ):ℂ))*(∫ ω,H ω ∂μ)) :
    HasLaw X (gaussianReal 0 v) μ ∧
      Indep m (MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)) μ := by
  letI : MeasurableSpace Ω := m0
  exact hasLaw_indep_of_restricted_maps m μ (gaussianReal 0 v) X hX
    (gaussian_restricted_law_of_tested_characteristic m μ hm X hX v htest)

end
end LSV
