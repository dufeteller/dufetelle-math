import Foundations.Analysis.AnalyticSmallForcedBranch
import DufetelleMath.MathematicalFinance.CIRMixedRelativeFluxProfiles

/-! Analytic CIR calibration branches from bounded mixed products and a state inverse. -/

open Metric Set
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {A X D F Y : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Nontrivial A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

local notation "E" => WithLp 1 (X × D)

/-- The state derivative in the mixed CIR profile residual subtracts the
horizontal quotient correction and the half-strength covariance correction. -/
theorem centeredSourceResidualStateDerivative_cirMixedProfiles
    (rate : X →L[ℝ] Y) (I : (F × F) →L[ℝ] Y)
    (L : A →L[ℝ] F) (B : A →L[ℝ] X →L[ℝ] F) (U : E →L[ℝ] X) (H P K : E →L[ℝ] A) :
    let S := H+P-K
    let V := (B 1).comp U
    let D₀ := (L.comp S+V).prod (L.comp ((1/2 : ℝ) • S)+V)
    centeredSourceResidualStateDerivative rate (I ∘ cirMixedRelativeFluxProfiles L B U H P K) 0 0 =
      rate-(I.comp D₀).comp sumStateInclusion := by
  intro S V D₀
  let N := cirMixedRelativeFluxProfiles L B U H P K
  have hD₀ : HasFDerivAt N D₀ 0 := (cirMixedRelativeFluxProfiles_analytic_and_deriv L B U H P K).2
  have hN : fderiv ℝ (I ∘ N) 0 = I.comp D₀ := (I.hasFDerivAt.comp 0 hD₀).fderiv
  have hz : (WithLp.toLp 1 ((0 : X),(0 : D)) : E) = 0 := rfl
  change rate-(fderiv ℝ (I ∘ N) (WithLp.toLp 1 ((0 : X),(0 : D)))).comp sumStateInclusion = _
  rw [hz,hN]

/-- Bounded mixed products and a physical state inverse for the two
linearized profiles give an analytic locally unique branch for all small
reference defects and surface perturbations. -/
theorem exists_cirMixedProfiles_analytic_forced_branch
    (rate : X →L[ℝ] Y) (I : (F × F) →L[ℝ] Y)
    (L : A →L[ℝ] F) (B : A →L[ℝ] X →L[ℝ] F) (U : E →L[ℝ] X) (H P K : E →L[ℝ] A) :
    let S := H+P-K
    let V := (B 1).comp U
    let D₀ := (L.comp S+V).prod (L.comp ((1/2 : ℝ) • S)+V)
    let N := I ∘ cirMixedRelativeFluxProfiles L B U H P K
    (rate-(I.comp D₀).comp sumStateInclusion).IsInvertible →
    ∃ (r d δ : ℝ), 0 < r ∧ 0 < d ∧ 0 < δ ∧
      ∀ f : Y, ‖f‖ ≤ δ → ∃ u : D → X,
        AnalyticOnNhd ℝ u (ball 0 d) ∧
        ∀ e ∈ closedBall 0 d, u e ∈ closedBall 0 r ∧ centeredSourceResidual rate N (u e) e = f ∧
          ∀ x ∈ closedBall 0 r, centeredSourceResidual rate N x e = f → x = u e := by
  intro S V D₀ N hJ
  have h := (cirMixedRelativeFluxProfiles_analytic_and_deriv L B U H P K).1
  have hN : AnalyticAt ℝ N 0 := (I.analyticAt _).comp h
  have he : centeredSourceResidualStateDerivative rate N 0 0 = rate-(I.comp D₀).comp sumStateInclusion :=
    centeredSourceResidualStateDerivative_cirMixedProfiles rate I L B U H P K
  have hJ' : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible := he.symm ▸ hJ
  exact exists_analytic_small_forced_centeredSourceResidual rate N hN hJ'

end DufetelleMath.MathematicalFinance.BanachLSV
