/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicTangentBochner
import DufetelleMath.MathematicalFinance.PeriodicRecalibrationBranch
import DufetelleMath.MathematicalFinance.PeriodicHigherFourierModes

/-! Conservation of the spatial integral in the periodic recalibration equation. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)
private abbrev zeroIndex (s : ℕ) : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩

private noncomputable abbrev M (s : ℕ) :=
  periodicHigherFourierCoefficient zero_lt_one zero_lt_one s (fun _ => 0)

/-- At frequency zero the Fourier coefficient is the integral of the value
coordinate on the spatial cell. -/
theorem periodicHigherFourierCoefficient_zero_eq_integral (s : ℕ) (u : H s) :
    M s u = ∫ z, (↑(u.val (zeroIndex s) z) : ℂ) ∂((cellMeasure 1).prod (cellMeasure 1)) := by
  let ν := (cellMeasure 1).prod (cellMeasure 1)
  let C := Complex.ofRealCLM.compLpL 2 ν
  change ⟪rectangleFourierBasis zero_lt_one zero_lt_one (0 : Fin 2 → ℤ), C (u.val (zeroIndex s))⟫_ℂ = _
  rw [rectangle_fourier_coefficient]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (u.val (zeroIndex s))] with z hz
  rw [UnitAddTorus.mFourier_zero]
  change (starRingEnd ℂ) 1 * (C (u.val (zeroIndex s))) z = _
  rw [map_one, one_mul]
  exact hz

/-- The zero mode vanishes exactly when the real spatial integral vanishes. -/
theorem periodicHigherFourierCoefficient_zero_iff_mean_zero (s : ℕ) (u : H s) :
    M s u = 0 ↔ (∫ z, u.val (zeroIndex s) z ∂((cellMeasure 1).prod (cellMeasure 1))) = 0 := by
  rw [periodicHigherFourierCoefficient_zero_eq_integral]
  let _ : IsFiniteMeasure (cellMeasure 1) := ⟨by simp [cellMeasure, Real.volume_Icc]⟩
  have iU := (Lp.memLp (u.val (zeroIndex s))).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  change (∫ z, Complex.ofRealCLM (u.val (zeroIndex s) z) ∂((cellMeasure 1).prod (cellMeasure 1))) = 0 ↔ _
  rw [Complex.ofRealCLM.integral_comp_comm iU]
  exact Complex.ofReal_eq_zero

private theorem mass_restrict {r s : ℕ} (hrs : r ≤ s) (u : H s) :
    M r (periodicSobolevHnRestrict 1 1 hrs u) = M s u := rfl

private theorem mass_dx (s : ℕ) (u : H (s+1)) : M s (periodicSobolevHnDx 1 1 s u) = 0 := by
  have h := periodicSobolevHn_fourier_tests (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one
    (s+1) u (zeroIndex s).shiftX (fun _ => 0)
  change M s (periodicSobolevHnDx 1 1 s u) =
    rectangleDerivativeMultiplier 1 0 ^ (1 : ℕ) *
      (rectangleDerivativeMultiplier 1 0 ^ (0 : ℕ) * M (s+1) u) at h
  simpa [rectangleDerivativeMultiplier] using h

private theorem mass_dy (s : ℕ) (u : H (s+1)) : M s (periodicSobolevHnDy 1 1 s u) = 0 := by
  have h := periodicSobolevHn_fourier_tests (Lx := 1) (Ly := 1) zero_lt_one zero_lt_one
    (s+1) u (zeroIndex s).shiftY (fun _ => 0)
  change M s (periodicSobolevHnDy 1 1 s u) =
    rectangleDerivativeMultiplier 1 0 ^ (0 : ℕ) *
      (rectangleDerivativeMultiplier 1 0 ^ (1 : ℕ) * M (s+1) u) at h
  simpa [rectangleDerivativeMultiplier] using h

set_option maxHeartbeats 2300000 in
/-- Each of the four spatial source terms has zero Fourier coefficient at frequency zero. -/
theorem periodicSobolevTimeSourceOperators_zero_mode (s : ℕ) (i : Fin 4) (u : H (s+2)) :
    M s (periodicSobolevTimeSourceOperators s i u) = 0 := by
  fin_cases i
  · change M s ((1/2 : ℝ) • (periodicSobolevHnDx 1 1 s (periodicSobolevHnDx 1 1 (s+1) u) +
      periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (periodicSobolevHnDx 1 1 (s+1) u))) = 0
    simp only [map_smul, map_add, mass_dx, mass_restrict, add_zero, smul_zero]
  · exact mass_dx s _
  · change M s ((1/2 : ℝ) • periodicSobolevHnDy 1 1 s (periodicSobolevHnDy 1 1 (s+1) u)) = 0
    rw [map_smul, mass_dy, smul_zero]
  · change M s (periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (periodicSobolevHnDy 1 1 (s+1) u)) = 0
    rw [mass_restrict, mass_dy]

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ}

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- Every Bochner source term from the time algebra has zero spatial mean mode. -/
theorem periodicTimeAlgebraSourceOperator_zero_mode
    (w : PeriodicSobolevTimeAlgebra hT s) (i : Fin 4) :
    (M s).compLpL 2 (μ T) (periodicTimeAlgebraSourceOperator i w) = 0 := by
  let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  have he := (M s).coeFn_compLpL (D i w)
  have hv := periodicTimeAlgebraSourceOperator_ae_value w i
  apply Lp.ext
  filter_upwards [he, hv, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ T)] with t h₁ h₂ h₃
  change (M s).compLpL 2 (μ T) (D i w) t = (0 : Lp ℂ 2 (μ T)) t
  rw [h₁, h₂, h₃]
  exact periodicSobolevTimeSourceOperators_zero_mode s i (w.toGraph.val.2 t)

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The nonlinear periodic source has no spatial mean mode. -/
theorem periodicPhysicalNonlinearSource_zero_mode [Fact (4 ≤ s)]
    (a v p ρ η b sqrtc da dv dp dρ dη db : PeriodicSobolevTimeAlgebra hT s) :
    (M s).compLpL 2 (μ T) (periodicPhysicalNonlinearSource a v p ρ η b sqrtc da dv dp dρ dη db) = 0 := by
  let Q := (M s).compLpL 2 (μ T)
  let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
  let x := periodicPhysicalRelativePriceIncrements a v p da dv dp
  let C := periodicNormalizedPriceCoefficients (periodicPhysicalPriceCoefficient a v p) sqrtc x
  change Q (D 0 (C.1 * (p+dp)) + D 1 ((ρ+dρ) * (η+dη) * C.2 * (p+dp)) +
    D 2 ((η+dη)^2 * (p+dp)) - D 3 ((b+db)*(p+dp))) = 0
  simp only [map_sub, map_add, Q, D, periodicTimeAlgebraSourceOperator_zero_mode, add_zero, sub_zero]

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- Zero mean of the temporal derivative forces zero mean of the continuous
trace at all times on the unit torus, including the endpoints. -/
theorem periodicHigherContinuousTrace_zero_mode_of_rate
    (g : periodicHigherEnergyGraph 1 1 T s)
    (hrate : (M s).compLpL 2 (μ T) g.val.2 = 0) :
    ∀ t : ↥(Icc 0 T), M (s+1) (periodicHigherContinuousTrace hT s g t) = 0 := by
  let _ : CompleteSpace (H s) := completeSpace_periodicSobolevHn 1 1 s
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let C := M (s+1)
  let B := periodicHigherContinuousTrace hT s g
  let v (t : ℝ) := C (B (Analysis.clampTimeInterval hT t))
  have cv : Continuous v := C.continuous.comp (B.continuous.comp (Analysis.clampTimeInterval hT).continuous)
  have hB := periodicHigherContinuousTrace_spec hT s g
  have hd : (fun t => M s (g.val.2 t)) =ᵐ[μ T] (0 : ℝ → ℂ) := by
    have e := (M s).coeFn_compLpL g.val.2
    rw [hrate] at e
    exact e.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ T))
  have hder : IntervalIntegrable (fun t => g.val.2 t) (μ T) 0 T :=
    ((Lp.memLp g.val.2).integrable (by norm_num)).intervalIntegrable
  have hvalue := (Analysis.mem_zeroTraceTimeGraph J 0 g.val.1 g.val.2).mp g.prop
  have ev : v =ᵐ[μ T] (0 : ℝ → ℂ) := by
    filter_upwards [hB.2, hvalue, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc]
      with t ht htJ htI
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le htI.1.le, uIcc_of_le hT]
      exact Icc_subset_Icc_right htI.2
    change C (B (Analysis.clampTimeInterval hT t)) = 0
    rw [ht, mass_restrict]
    calc
      M (s+2) (g.val.1 t) = M s (J (g.val.1 t)) := rfl
      _ = M s (∫ r in 0..t, g.val.2 r ∂μ T) := congrArg (M s) htJ
      _ = ∫ r in 0..t, M s (g.val.2 r) ∂μ T :=
        ((M s).intervalIntegral_comp_comm (hder.mono_set hsub)).symm
      _ = 0 := by
        rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hd)]
        simp
  intro t
  have eq : EqOn v (0 : ℝ → ℂ) (Icc 0 T) := by
    by_cases h : T = 0
    · intro q hq
      have z : q = 0 := le_antisymm (h ▸ hq.2) hq.1
      rw [z]
      change C (B (Analysis.clampTimeInterval hT 0)) = 0
      rw [Analysis.clampTimeInterval_apply_of_mem hT (left_mem_Icc.mpr hT), hB.1, map_zero]
    · have hI : v =ᵐ[volume.restrict (Ioo 0 T)] (0 : ℝ → ℂ) := by
        rwa [restrict_Ioo_eq_restrict_Ioc]
      have eqI := Measure.eqOn_Ioo_of_ae_eq volume hI cv.continuousOn continuousOn_const
      exact eqI.of_subset_closure cv.continuousOn continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo (Ne.symm h)])
  have H := eq t.prop
  change C (B (Analysis.clampTimeInterval hT t.val)) = 0 at H
  rwa [Analysis.clampTimeInterval_apply_of_mem hT t.prop] at H

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The state-and-data source has zero mean mode after decoding the increment. -/
theorem periodicSourceOnSumIncrements_zero_mode [Fact (4 ≤ s)]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s)
    (z : PeriodicStateDataIncrements hT s D) :
    (M s).compLpL 2 (μ T) (periodicSourceOnSumIncrements K a v p ρ η b sqrtc z) = 0 := by
  let δ := periodicSumNormIncrements K z
  exact periodicPhysicalNonlinearSource_zero_mode a v p ρ η b sqrtc (δ 1) (δ 2) (δ 0) (δ 3) (δ 4) (δ 5)

set_option maxHeartbeats 5400000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Every solution of the centered recalibration equation has zero mass
increment at every time. -/
theorem periodicRecalibration_mass_increment_eq_zero [Fact (4 ≤ s)]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (K : D →L[ℝ] Fin 5 → PeriodicSobolevTimeAlgebra hT s)
    (a v p ρ η b sqrtc : PeriodicSobolevTimeAlgebra hT s)
    (u : periodicRenormalizedHigherEnergyGraph hT s) (d : D)
    (hzero : Analysis.centeredSourceResidual (periodicRenormalizedRate hT s)
      (periodicSourceOnSumIncrements K a v p ρ η b sqrtc) u d = 0) :
    ∀ t : ↥(Icc 0 T),
      let w := periodicHigherContinuousTrace hT s (periodicRenormalizedToOriginal hT s u) t
      (∫ z, w.val (zeroIndex (s+1)) z ∂((cellMeasure 1).prod (cellMeasure 1))) = 0 := by
  let X := periodicRenormalizedHigherEnergyGraph hT s
  let Y := Lp (H s) 2 (μ T)
  let N := periodicSourceOnSumIncrements K a v p ρ η b sqrtc
  let Q : Y →L[ℝ] Lp ℂ 2 (μ T) := (M s).compLpL 2 (μ T)
  let rate : X →L[ℝ] Y := periodicRenormalizedRate hT s
  have hN (z : PeriodicStateDataIncrements hT s D) : Q (N z) = 0 :=
    periodicSourceOnSumIncrements_zero_mode K a v p ρ η b sqrtc z
  have hz : rate u + N 0 - N (WithLp.toLp 1 (u,d)) = 0 := hzero
  have he := congrArg Q hz
  rw [map_sub, map_add, hN, hN, add_zero, sub_zero, map_zero] at he
  intro t w
  exact (periodicHigherFourierCoefficient_zero_iff_mean_zero (s+1) w).mp
    (periodicHigherContinuousTrace_zero_mode_of_rate (hT := hT)
      (periodicRenormalizedToOriginal hT s u) he t)

end DufetelleMath.MathematicalFinance
