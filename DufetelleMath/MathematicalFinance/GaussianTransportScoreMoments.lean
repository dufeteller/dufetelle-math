/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.FiniteMomentsAlgebra
import DufetelleMath.MathematicalFinance.GaussianTransportMixedDerivative

/-! Finite moments of nonlinear Gaussian transport scores. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- The first and mixed relative scores have all finite moments whenever
the needed terminal jets and reciprocal Jacobian do. The formula is
evaluated under the law of the reserve and the frozen data. -/
theorem gaussian_transport_relative_scores_all_finite_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g j j₁ j₂ P P₁ P₂ Q Q₁ Q₂ Zkl Zgkl : Ω → ℝ)
    (hg : HasLaw g (gaussianReal 0 1) μ) (hj : HasAllFiniteMoments μ j⁻¹)
    (hj₁ : HasAllFiniteMoments μ j₁) (hj₂ : HasAllFiniteMoments μ j₂)
    (hP : HasAllFiniteMoments μ P) (hP₁ : HasAllFiniteMoments μ P₁) (hP₂ : HasAllFiniteMoments μ P₂)
    (hQ : HasAllFiniteMoments μ Q) (hQ₁ : HasAllFiniteMoments μ Q₁) (hQ₂ : HasAllFiniteMoments μ Q₂)
    (hZkl : HasAllFiniteMoments μ Zkl) (hZgkl : HasAllFiniteMoments μ Zgkl) :
    let I := fun (v v' : Ω → ℝ) z => gaussianIntegrationByPartsWeight (g z) (v z) (v' z)
    let A₀ := P*Q
    let A₁ := P₁*Q+P*Q₁
    let A₂ := P₂*Q+2*P₁*Q₁+P*Q₂
    let Y := A₀/j
    let Y₁ := A₁/j-A₀*j₁/j^2
    let Y₂ := A₂/j-2*A₁*j₁/j^2-A₀*j₂/j^2+2*A₀*j₁^2/j^3
    let flux := Zkl+I Y Y₁
    let flux₁ := Zgkl+Y+I Y₁ Y₂
    HasAllFiniteMoments μ (I (P/j) (P₁/j-P*j₁/j^2)) ∧
      HasAllFiniteMoments μ (I (Q/j) (Q₁/j-Q*j₁/j^2)) ∧
      HasAllFiniteMoments μ (I (flux/j) (flux₁/j-flux*j₁/j^2)) := by
  intro I A₀ A₁ A₂ Y Y₁ Y₂ flux flux₁
  have hgMom : HasAllFiniteMoments μ g := by
    intro p hp
    exact ((hg.map_eq.symm ▸ memLp_id_gaussianReal' p hp)).comp_of_map hg.aemeasurable
  have hTwo : HasAllFiniteMoments μ (2 : Ω → ℝ) := HasAllFiniteMoments.const 2
  have hDiv {f : Ω → ℝ} (hf : HasAllFiniteMoments μ f) (n : ℕ) :
      HasAllFiniteMoments μ (f/j^n) := by
    simpa only [div_eq_mul_inv,inv_pow] using hf.mul (hj.pow n)
  have hDivOne {f : Ω → ℝ} (hf : HasAllFiniteMoments μ f) : HasAllFiniteMoments μ (f/j) := by
    simpa only [pow_one] using hDiv hf 1
  have hI {f f' : Ω → ℝ} (hf : HasAllFiniteMoments μ f) (hf' : HasAllFiniteMoments μ f') :
      HasAllFiniteMoments μ (I f f') := (hgMom.mul hf).sub hf'
  have hA₀ : HasAllFiniteMoments μ A₀ := hP.mul hQ
  have hA₁ : HasAllFiniteMoments μ A₁ := (hP₁.mul hQ).add (hP.mul hQ₁)
  have hA₂ : HasAllFiniteMoments μ A₂ :=
    ((hP₂.mul hQ).add ((hTwo.mul hP₁).mul hQ₁)).add (hP.mul hQ₂)
  have hY : HasAllFiniteMoments μ Y := hDivOne hA₀
  have hY₁ : HasAllFiniteMoments μ Y₁ := (hDivOne hA₁).sub (hDiv (hA₀.mul hj₁) 2)
  have hY₂ : HasAllFiniteMoments μ Y₂ :=
    (((hDivOne hA₂).sub (hDiv ((hTwo.mul hA₁).mul hj₁) 2)).sub
      (hDiv (hA₀.mul hj₂) 2)).add (hDiv ((hTwo.mul hA₀).mul (hj₁.pow 2)) 3)
  have hFlux : HasAllFiniteMoments μ flux := hZkl.add (hI hY hY₁)
  have hFlux₁ : HasAllFiniteMoments μ flux₁ := (hZgkl.add hY).add (hI hY₁ hY₂)
  exact ⟨hI (hDivOne hP) ((hDivOne hP₁).sub (hDiv (hP.mul hj₁) 2)),
    hI (hDivOne hQ) ((hDivOne hQ₁).sub (hDiv (hQ.mul hj₁) 2)),
    hI (hDivOne hFlux) ((hDivOne hFlux₁).sub (hDiv (hFlux.mul hj₁) 2))⟩

end DufetelleMath.MathematicalFinance
