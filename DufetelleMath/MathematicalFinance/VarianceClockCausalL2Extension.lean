/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ContinuousL2Duality
import DufetelleMath.MathematicalFinance.CausalVarianceCurve
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Calendar prefix bounds and L² extension of the occupation differential. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- A prefix-energy Lipschitz estimate transfers to the derivative
of the occupied moment at each fixing time. -/
theorem abs_varianceClock_causal_derivative_apply_le
    {T : ℝ} (hT : 0 ≤ T)
    (M : C(Icc (0 : ℝ) T,ℝ) → C(Icc (0 : ℝ) T,ℝ))
    (u : C(Icc (0 : ℝ) T,ℝ)) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    (hD : HasFDerivAt M D u) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hBound : ∀ v, ‖v-u‖ < r → ∀ t : Icc (0 : ℝ) T, |M v t-M u t| ≤ K*
      Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (v (projIcc 0 T hT s)-u (projIcc 0 T hT s))^2))
    (k : C(Icc (0 : ℝ) T,ℝ)) (t : Icc (0 : ℝ) T) :
    |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (k (projIcc 0 T hT s))^2) := by
  let f := fun s : ℝ => M (u+s • k) t
  let E := ∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2
  have hPath : HasDerivAt (fun s : ℝ => u+s • k) k 0 := by
    have h : HasDerivAt (fun s : ℝ => u+id s • k) (0+(1 : ℝ) • k) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) u).add ((hasDerivAt_id (0 : ℝ)).smul_const k)
    simpa only [zero_add,one_smul,id_eq] using h
  have hAt : HasFDerivAt M D (u+(0 : ℝ) • k) := by simpa only [zero_smul,add_zero] using hD
  have hDpath : HasDerivAt (M ∘ fun s : ℝ => u+s • k) (D k) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hAt hPath
  let eval : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have hEval : HasFDerivAt eval eval (M (u+(0 : ℝ) • k)) := eval.hasFDerivAt
  have he : HasDerivAt (eval ∘ (M ∘ fun s : ℝ => u+s • k)) (eval (D k)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hEval hDpath
  have hf : HasDerivAt f (D k t) 0 := he
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, ‖s • k‖ < r := by
    have hc := ((continuous_id.smul (continuous_const (y := k))).norm).continuousAt (x := (0 : ℝ))
    change Tendsto (fun s : ℝ => ‖s • k‖) (𝓝 0) (𝓝 ‖(0 : ℝ) • k‖) at hc
    rw [zero_smul,norm_zero] at hc
    exact hc.eventually_lt_const hr
  have hLip : ∀ᶠ s : ℝ in 𝓝 0, ‖f s-f 0‖ ≤ (K*Real.sqrt E)*‖s-0‖ := by
    filter_upwards [hNear] with s hs
    have hNear' : ‖(u+s • k)-u‖ < r := by simpa only [add_sub_cancel_left] using hs
    have hb := hBound (u+s • k) hNear' t
    change |f s-M u t| ≤ K*Real.sqrt (∫ q in (0 : ℝ)..(t : ℝ),
      ((u+s • k) (projIcc 0 T hT q)-u (projIcc 0 T hT q))^2) at hb
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,add_sub_cancel_left,
      mul_pow,intervalIntegral.integral_const_mul] at hb
    change |f s-M u t| ≤ K*Real.sqrt (s^2*E) at hb
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at hb
    simpa only [f,zero_smul,add_zero,Real.norm_eq_abs,sub_zero,mul_assoc,mul_comm (Real.sqrt E)] using hb
  have h := norm_deriv_le_of_lip' (mul_nonneg hK (Real.sqrt_nonneg _)) hLip
  simpa only [hf.deriv,Real.norm_eq_abs] using h

/-- Lebesgue time measure on the compact calibration horizon. -/
noncomputable def varianceClockTimeMeasure (T : ℝ) : Measure (Icc (0 : ℝ) T) :=
  (volume.restrict (Ioc (0 : ℝ) T)).comap Subtype.val

instance varianceClockTimeMeasure_isFinite (T : ℝ) : IsFiniteMeasure (varianceClockTimeMeasure T) := by
  unfold varianceClockTimeMeasure
  infer_instance

/-- The L² norm of a continuous curve is the square-root calendar energy. -/
theorem norm_varianceClockTime_toLp {T : ℝ} (hT : 0 ≤ T) (k : C(Icc (0 : ℝ) T,ℝ)) :
    ‖ContinuousMap.toLp 2 (varianceClockTimeMeasure T) ℝ k‖ =
      Real.sqrt (∫ s in (0 : ℝ)..T,(k (projIcc 0 T hT s))^2) := by
  let ν := varianceClockTimeMeasure T
  have hRep : (ContinuousMap.toLp 2 ν ℝ k : Icc (0 : ℝ) T → ℝ) =ᵐ[ν] k :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν k
  change ‖ContinuousMap.toLp 2 ν ℝ k‖ = _
  rw [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) k.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [← one_div,Real.sqrt_eq_rpow]
  congr 1
  let F := fun s : ℝ => (k (projIcc 0 T hT s))^2
  have hEq (t : Icc (0 : ℝ) T) : (k t)^2 = (k (projIcc 0 T hT t.val))^2 := by
    rw [projIcc_val]
  calc
    _ = ∫ (t : Icc (0 : ℝ) T),(k (projIcc 0 T hT t.val))^2 ∂ν := integral_congr_ae (ae_of_all _ hEq)
    _ = ∫ s in Icc (0 : ℝ) T,F s ∂volume.restrict (Ioc (0 : ℝ) T) :=
      integral_subtype_comap measurableSet_Icc F
    _ = _ := by
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_right.mpr Ioc_subset_Icc_self,intervalIntegral.integral_of_le hT]

/-- A causal occupation differential on continuous heights extends to
a bounded operator from L² shocks into continuous occupation curves. -/
theorem exists_varianceClock_causalL2_extension
    {T : ℝ} (hT : 0 ≤ T) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) :
    let ν := varianceClockTimeMeasure T
    ∃ A : Lp ℝ 2 ν →L[ℝ] C(Icc (0 : ℝ) T,ℝ), ‖A‖ ≤ K ∧
      ∀ k, A (ContinuousMap.toLp 2 ν ℝ k) = D k := by
  intro ν
  let e := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
  have hDense : DenseRange e := ContinuousMap.toLp_denseRange ℝ ν ℝ (by norm_num)
  have hBudget (k : C(Icc (0 : ℝ) T,ℝ)) : ‖D k‖ ≤ K*‖e k‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hK (norm_nonneg _))).mpr
    intro t
    have he : (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2) ≤
        ∫ s in (0 : ℝ)..T,(k (projIcc 0 T hT s))^2 := by
      let F := fun s => (k (projIcc 0 T hT s))^2
      have hF : Continuous F := (k.continuous.comp continuous_projIcc).pow 2
      have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF.intervalIntegrable 0 t.val) (hF.intervalIntegrable t.val T)
      have hPos := intervalIntegral.integral_nonneg_of_forall (μ := volume) t.2.2
        (fun r => sq_nonneg (k (projIcc 0 T hT r)))
      change (∫ s in (0 : ℝ)..(t : ℝ),F s)+(∫ s in (t : ℝ)..T,F s) = ∫ s in (0 : ℝ)..T,F s at hAdd
      linarith only [hAdd,hPos]
    rw [Real.norm_eq_abs,show ‖e k‖ = _ from norm_varianceClockTime_toLp hT k]
    exact (hBound k t).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hK)
  let A := D.toLinearMap.extendOfNorm e.toLinearMap
  exact ⟨A,LinearMap.opNorm_extendOfNorm_le hDense hK hBudget,
    LinearMap.extendOfNorm_eq hDense ⟨K,hBudget⟩⟩

end DufetelleMath.MathematicalFinance
