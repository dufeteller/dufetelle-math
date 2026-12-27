/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedSourceBranch
import DufetelleMath.MathematicalFinance.PeriodicPhysicalReference
import DufetelleMath.MathematicalFinance.PeriodicSourceSumNorm

/-! The quantitative recalibration branch on the periodic parabolic graph. -/

open Metric Set
open MeasureTheory
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev X := periodicRenormalizedHigherEnergyGraph hT s
private noncomputable abbrev D (T : ℝ) (s : ℕ) := PeriodicContinuousDataIncrements T s

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- At the reference, the centered state derivative agrees with the physical
state residual derivative on the renormalized graph. -/
theorem periodicCenteredSourceResidualStateDerivative_eq
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    (hN : DifferentiableAt ℝ (periodicSourceOnContinuousData a v p ρ η b sqrtc) 0) :
    Analysis.centeredSourceResidualStateDerivative (periodicRenormalizedRate hT s)
      (periodicSourceOnContinuousData a v p ρ η b sqrtc) 0 0 =
      fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0 := by
  let X₀ := X (hT := hT) (s := s)
  let D₀ := D T s
  let Y₀ := Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))
  let r : X₀ →L[ℝ] Y₀ := periodicRenormalizedRate hT s
  let N := periodicSourceOnContinuousData a v p ρ η b sqrtc
  have he := @Analysis.centeredSourceResidualStateDerivative_zero_eq_fderiv X₀ D₀ Y₀
    (inferInstance : NormedAddCommGroup X₀) (inferInstance : NormedSpace ℝ X₀)
    (inferInstance : NormedAddCommGroup D₀) (inferInstance : NormedSpace ℝ D₀)
    (inferInstance : NormedAddCommGroup Y₀) (inferInstance : NormedSpace ℝ Y₀) r N hN
  have h : (fun x : X₀ => r x - N (WithLp.toLp 1 (x,(0 : D₀)))) =
      periodicParabolicStateResidual a v p ρ η b sqrtc := by
    funext x
    have hz := periodicSourceOnSumIncrements_zero_data (hT := hT) (s := s)
      (Data := D₀) (periodicContinuousDataCoordinates (hT := hT) (s := s)) a v p ρ η b sqrtc x
    exact congrArg (fun y : Y₀ => r x - y) hz
  exact he.trans (congrArg (fun f : X₀ → Y₀ => fderiv ℝ f 0) h)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The periodic source realizes the analytic perturbation branch of
Section 5 on the explicit radii, with the three stated derivative bounds. -/
theorem exists_analytic_periodicRecalibrationBranch
    (a v p ρ η b sqrtc : Z (hT := hT) (s := s))
    {R B : ℝ} (hR₀ : 0 < R) (hR : R ≤ 1) (hB : 0 < B)
    (hra : R * ‖a⁻¹ʳ‖ ≤ 1/2) (hrv : R * ‖v⁻¹ʳ‖ ≤ 1/2)
    (hrq : R * ‖(periodicPriceFibreAverage p)⁻¹ʳ‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖(periodicPriceFibreAverage (v*p))⁻¹ʳ‖ ≤ 1/2)
    (hJ : (fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).IsInvertible)
    (hInv : ‖(fderiv ℝ (periodicParabolicStateResidual a v p ρ η b sqrtc) 0).inverse‖ ≤ B) :
    let M := periodicNonlinearSourceReferenceBound p ρ η b (periodicPhysicalPriceCoefficient a v p) sqrtc
    let H (j : ℕ) := (2*j/R)^j * M
    Analysis.HasAnalyticSourceBranch (periodicRenormalizedRate hT s)
      (periodicSourceOnContinuousData a v p ρ η b sqrtc) R B (H 1) (H 2) (H 3) := by
  intro M H
  let X₀ := X (hT := hT) (s := s)
  let D₀ := D T s
  let Y₀ := Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))
  let _ : CompleteSpace (periodicSobolevHn 1 1 s) := completeSpace_periodicSobolevHn 1 1 s
  let _ : CompleteSpace (periodicSobolevHn 1 1 (s+2)) := completeSpace_periodicSobolevHn 1 1 (s+2)
  let rate : X₀ →L[ℝ] Y₀ := periodicRenormalizedRate hT s
  let N : WithLp 1 (X₀ × D₀) → Y₀ := periodicSourceOnContinuousData a v p ρ η b sqrtc
  have hM : 0 < M := by
    dsimp only [M, periodicNonlinearSourceReferenceBound, BanachLSV.nonlinearSourceReferenceBound]
    positivity
  have hp₁ : 0 < H 1 := by dsimp only [H]; positivity
  have hp₂ : 0 < H 2 := by dsimp only [H]; positivity
  have hp₃ : 0 ≤ H 3 := by dsimp only [H]; positivity
  obtain ⟨hN,hk⟩ := analyticOnNhd_and_cauchy_periodicSourceOnContinuousData (hT := hT) (s := s)
    a v p ρ η b sqrtc hR₀ hR hra hrv hrq hrA
  have h0 : DifferentiableAt ℝ N 0 := (hN 0 (mem_ball_self hR₀)).differentiableAt
  have he := periodicCenteredSourceResidualStateDerivative_eq (hT := hT) (s := s) a v p ρ η b sqrtc h0
  have hA : (Analysis.centeredSourceResidualStateDerivative rate N 0 0).IsInvertible := he.symm ▸ hJ
  have hAnorm : ‖(Analysis.centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B :=
    he.symm ▸ hInv
  exact @Analysis.exists_analytic_centeredSourceResidual_branch X₀ D₀ Y₀
    (inferInstance : NormedAddCommGroup X₀) (inferInstance : NormedSpace ℝ X₀)
    (inferInstance : CompleteSpace X₀)
    (inferInstance : NormedAddCommGroup D₀) (inferInstance : NormedSpace ℝ D₀)
    (inferInstance : NormedAddCommGroup Y₀) (inferInstance : NormedSpace ℝ Y₀)
    (inferInstance : CompleteSpace Y₀) (inferInstance : CompleteSpace D₀)
    rate N R B (H 1) (H 2) (H 3) hR₀ hB hp₁ hp₂ hp₃ hN (hk 1 (by decide)) (hk 2 (by decide))
    (hk 3 (by decide)) hA hAnorm
end DufetelleMath.MathematicalFinance
