/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass
import Foundations.Analysis.SmoothLinearEvolutionDerivativeBound
import Foundations.Analysis.TranslationOrbitIteratedDerivative
import Foundations.Analysis.AdjointTranslationGroup
import Foundations.Analysis.SmoothTransportedEvolution

/-! Smooth zero-trace evolution orbits and their quantitative derivatives. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (X →L[ℝ] ℝ)
local notation "B" => ↥(Lp Y 2 τ)
local notation "S" => ↥(Lp (X →L[ℝ] Y) ⊤ τ)

/-- The spatial-form transposition holds for the bounded classes and their
associated zero-trace evolution operators. -/
theorem zeroTraceEvolutionOfClass_comp_graphMap (J : X →L[ℝ] Y)
    (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (hJ : J.comp P = Q.comp J)
    (A₀ A₁ : S) (he : ∀ᵐ t ∂τ, (A₁ t).comp P = Q.comp (A₀ t))
    (g : zeroTraceTimeGraph (μ := τ) J 0) :
    zeroTraceEvolutionOfClass J A₁ (zeroTraceTimeGraphMap J J 0 P Q hJ g) =
      Q.compLpL 2 τ (zeroTraceEvolutionOfClass J A₀ g) := by
  have h₀ := zeroTraceEvolutionOfClass_eq J A₀ A₀ (Lp.aestronglyMeasurable A₀) ‖A₀‖₊
    (ae_norm_le_boundedBochnerClass A₀) (EventuallyEq.refl _ _)
  have h₁ := zeroTraceEvolutionOfClass_eq J A₁ A₁ (Lp.aestronglyMeasurable A₁) ‖A₁‖₊
    (ae_norm_le_boundedBochnerClass A₁) (EventuallyEq.refl _ _)
  rw [h₁,h₀]
  exact zeroTraceEvolutionOperator_comp_graphMap P Q J J hJ A₁ A₀
    (Lp.aestronglyMeasurable A₁) (Lp.aestronglyMeasurable A₀) ‖A₁‖₊ ‖A₀‖₊
    (ae_norm_le_boundedBochnerClass A₁) (ae_norm_le_boundedBochnerClass A₀) he g

/-- The solution orbit inherits the regularity of the form and load paths.
Its kth graph derivative is transported by the same graph shift. -/
theorem contDiff_classEvolutionOrbit (J : X →L[ℝ] Y)
    (P : ℝ → X →L[ℝ] X) (Q : ℝ → Y →L[ℝ] Y)
    (hJ : ∀ d, J.comp (P d) = (Q d).comp J)
    (hP : ∀ d e, P (d+e) = (P d).comp (P e)) (hQ : ∀ d e, Q (d+e) = (Q d).comp (Q e))
    (A : ℝ → S) (g : zeroTraceTimeGraph (μ := τ) J 0) (n : ℕ)
    (hA : ContDiff ℝ n A)
    (he : ∀ d, ∀ᵐ t ∂τ, (A d t).comp (P d) = (Q d).comp (A 0 t))
    (hInv : (zeroTraceEvolutionOfClass J (A 0)).IsInvertible)
    (hF : ContDiff ℝ n (fun d => (Q d).compLpL 2 τ (zeroTraceEvolutionOfClass J (A 0) g))) :
    let shift (d : ℝ) := zeroTraceTimeGraphMap (μ := τ) J J 0 (P d) (Q d) (hJ d)
    let u (d : ℝ) := shift d g
    ContDiff ℝ n u ∧ ∀ k ≤ n, ∀ d, iteratedDeriv k u d = shift d (iteratedDeriv k u 0) := by
  intro shift u
  let _ : CompleteSpace (zeroTraceTimeGraph (μ := τ) J 0) := completeSpace_zeroTraceTimeGraph J 0
  let E (d : ℝ) := zeroTraceEvolutionOfClass J (A d)
  let F (d : ℝ) := (Q d).compLpL 2 τ (E 0 g)
  have hE : ContDiffAt ℝ n E 0 := contDiffAt_zeroTraceEvolutionOfClass J hA.contDiffAt
  have hEq (d : ℝ) : E d (u d) = F d :=
    zeroTraceEvolutionOfClass_comp_graphMap J (P d) (Q d) (hJ d) (A 0) (A d) (he d) g
  have h₀ : ContDiffAt ℝ n u 0 :=
    contDiffAt_solution_of_eventually_linear_eq E F u hE hF.contDiffAt hInv (Eventually.of_forall hEq)
  have hAdd (d e : ℝ) : shift (d+e) = (shift d).comp (shift e) :=
    zeroTraceTimeGraphMap_add J 0 P Q hJ hP hQ d e
  have hu : ContDiff ℝ n u := contDiff_translationOrbit_of_contDiffAt shift hAdd g h₀
  exact ⟨hu,fun k hk => iteratedDeriv_translationOrbit shift hAdd g k (hu.of_le (by exact_mod_cast hk))⟩

end DufetelleMath.Analysis
