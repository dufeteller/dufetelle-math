/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherPhysicalBudgets
import DufetelleMath.MathematicalFinance.TangentHigherTerminalAdjoint
import DufetelleMath.MathematicalFinance.TangentAppendixWeightedEnergy

/-! Comparison of the physical energy norms with the periodic Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev ν := rectangleMeasure 1 1

private theorem tangentAppendixStateNorm_partialX_le_gradientNorm (k : ℕ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) :
    tangentAppendixStateNorm k (partialX u) ≤ tangentAppendixGradientNorm k u := by
  unfold tangentAppendixStateNorm tangentAppendixGradientNorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  change (lpNorm (mixedPartial (a.val.1.val,a.val.2.val) (partialX u)) 2 ν)^2 ≤ _
  rw [mixedPartial_partialX _ su]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem tangentAppendixStateNorm_partialY_le_gradientNorm (k : ℕ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) :
    tangentAppendixStateNorm k (partialY u) ≤ tangentAppendixGradientNorm k u := by
  unfold tangentAppendixStateNorm tangentAppendixGradientNorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  change (lpNorm (mixedPartial (a.val.1.val,a.val.2.val) (partialY u)) 2 ν)^2 ≤ _
  rw [mixedPartial_partialY _ su]
  exact le_add_of_nonneg_left (sq_nonneg _)

set_option maxHeartbeats 1300000 in
/-- The order-`k+1` graph norm of a smooth periodic field is at most the
maximum of the Appendix A state and gradient norms at order `k`. -/
theorem norm_smoothPeriodicHigherSobolevLinearMap_succ_le_tangentAppendixNorms (k : ℕ)
    (u : smoothPeriodicFunctions 1 1) :
    ‖smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u‖ ≤
      max (tangentAppendixStateNorm k u.val) (tangentAppendixGradientNorm k u.val) := by
  let J := smoothPeriodicHigherSobolevLinearMap 1 1 k
  let H := smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u
  let ux : smoothPeriodicFunctions 1 1 :=
    ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ 1 1 u.prop.1 u.prop.2⟩
  let uy : smoothPeriodicFunctions 1 1 :=
    ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ 1 1 u.prop.1 u.prop.2⟩
  have eR : periodicSobolevHnRestrict 1 1 (Nat.le_succ k) H = J u :=
    periodicSobolevHnRestrict_on_smooth 1 1 (Nat.le_succ k) u
  have eX : periodicSobolevHnDx 1 1 k H = J ux := periodicSobolevHnDx_on_smooth 1 1 k u
  have eY : periodicSobolevHnDy 1 1 k H = J uy := periodicSobolevHnDy_on_smooth 1 1 k u
  change ‖H‖ ≤ _
  calc
    _ = max ‖periodicSobolevHnRestrict 1 1 (Nat.le_succ k) H‖
        (max ‖periodicSobolevHnDx 1 1 k H‖ ‖periodicSobolevHnDy 1 1 k H‖) :=
      norm_periodicSobolevHn_succ_eq 1 1 k H
    _ = max ‖J u‖ (max ‖J ux‖ ‖J uy‖) := by rw [eR,eX,eY]
    _ ≤ _ := max_le ((norm_smoothPeriodicHigherSobolevLinearMap_le_tangentAppendixStateNorm k u).trans (le_max_left _ _))
      ((max_le ((norm_smoothPeriodicHigherSobolevLinearMap_le_tangentAppendixStateNorm k ux).trans
        (tangentAppendixStateNorm_partialX_le_gradientNorm k u.val u.prop.1))
        ((norm_smoothPeriodicHigherSobolevLinearMap_le_tangentAppendixStateNorm k uy).trans
          (tangentAppendixStateNorm_partialY_le_gradientNorm k u.val u.prop.1))).trans (le_max_right _ _))

/-- The squared order-`k+1` graph norm is controlled by the sum of the
squared Appendix A state and gradient norms. -/
theorem norm_smoothPeriodicHigherSobolevLinearMap_succ_sq_le_tangentAppendixNorms (k : ℕ)
    (u : smoothPeriodicFunctions 1 1) :
    ‖smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u‖^2 ≤
      tangentAppendixStateNorm k u.val ^ 2 + tangentAppendixGradientNorm k u.val ^ 2 := by
  have h := norm_smoothPeriodicHigherSobolevLinearMap_succ_le_tangentAppendixNorms k u
  have hb : max (tangentAppendixStateNorm k u.val) (tangentAppendixGradientNorm k u.val) ≤
      Real.sqrt (tangentAppendixStateNorm k u.val ^ 2 + tangentAppendixGradientNorm k u.val ^ 2) :=
    max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (h.trans hb) 2
  rwa [Real.sq_sqrt (by positivity)] at hsq

/-- The state and gradient budgets of Appendix A imply quantitative bounds
in the maximum norms of both relevant Sobolev graphs. -/
theorem tangentAppendix_graph_bounds_of_energy {T P L S g N : ℝ} (hT : 0 ≤ T) (k : ℕ)
    (u : ℝ → smoothPeriodicFunctions 1 1)
    (cU : ContinuousOn (fun t => ‖smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) (u t)‖) (Icc 0 T))
    (cA : ContinuousOn (fun t => tangentAppendixStateNorm k (u t).val) (Icc 0 T))
    (cD : ContinuousOn (fun t => tangentAppendixGradientNorm k (u t).val) (Icc 0 T))
    (hA : ∀ t ∈ Icc 0 T, tangentAppendixStateNorm k (u t).val ^ 2 ≤ P * S * N)
    (hD : (∫ t in (0 : ℝ)..T, tangentAppendixGradientNorm k (u t).val ^ 2) ≤
      L * (1 + T * P * S) * N / g) :
    (∀ t ∈ Icc 0 T, ‖smoothPeriodicHigherSobolevLinearMap 1 1 k (u t)‖^2 ≤ P * S * N) ∧
      (∫ t in (0 : ℝ)..T, ‖smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) (u t)‖^2) ≤
        (T * P * S + L * (1 + T * P * S) / g) * N := by
  refine ⟨fun t ht => ?_, ?_⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_smoothPeriodicHigherSobolevLinearMap_le_tangentAppendixStateNorm k (u t)) 2).trans (hA t ht)
  · have hcont {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 T)) : IntervalIntegrable v volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hT]
    have iU := hcont (cU.fun_pow 2)
    have iA := hcont (cA.fun_pow 2)
    have iD := hcont (cD.fun_pow 2)
    have hUi := intervalIntegral.integral_mono_on hT iU (iA.add iD)
      (fun t _ => norm_smoothPeriodicHigherSobolevLinearMap_succ_sq_le_tangentAppendixNorms k (u t))
    have hAi := intervalIntegral.integral_mono_on hT iA (continuous_const.intervalIntegrable _ _)
      (fun t ht => hA t ht)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hAi
    rw [intervalIntegral.integral_add iA iD] at hUi
    exact hUi.trans ((add_le_add hAi hD).trans_eq (by ring))

private theorem real_sum_of_squared_estimates {V Tr Dt F KL Cᵤ Cₜ : ℝ} (hF : 0 ≤ F)
    (hKL : 0 ≤ KL) (hCᵤ : 0 ≤ Cᵤ) (hCₜ : 0 ≤ Cₜ)
    (hᵤ : V^2 ≤ Cᵤ * F^2) (hₜ : Tr^2 ≤ Cₜ * F^2) (hd : Dt ≤ F + KL * V) :
    V + Tr + Dt ≤ (1 + (1 + KL) * Real.sqrt Cᵤ + Real.sqrt Cₜ) * F := by
  have hv := Real.le_sqrt_of_sq_le hᵤ
  have ht := Real.le_sqrt_of_sq_le hₜ
  rw [Real.sqrt_mul hCᵤ, Real.sqrt_sq hF] at hv
  rw [Real.sqrt_mul hCₜ, Real.sqrt_sq hF] at ht
  calc
    _ ≤ Real.sqrt Cᵤ * F + Real.sqrt Cₜ * F + (F + KL * (Real.sqrt Cᵤ * F)) :=
      add_le_add (add_le_add hv ht) (hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hKL)))
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- The order-`s` strong graph estimate once the squared value and trace
budgets have been obtained. The time derivative uses the explicit physical
coefficient bound for the spatial generator. -/
theorem tangentAppendix_strong_sum_of_squared_estimates {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (p : P)
    (B : Fin 6 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hjets : ∀ t (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2))
      (z : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)),
      ‖mixedPartial (α.val.1.val,α.val.2.val)
        (tangentHigherSmoothCoefficients (d (p,t)) (hx (p,t)) (hy (p,t)) i).val z.val‖ ≤ B i)
    (u : periodicHigherEnergyGraph 1 1 T s) (Cᵤ Cₜ : ℝ) (hCᵤ : 0 ≤ Cᵤ) (hCₜ : 0 ≤ Cₜ)
    (hᵤ : ‖u.val.1‖^2 ≤ Cᵤ * ‖tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u‖^2)
    (hₜ : ‖periodicHigherContinuousTrace hT s u‖^2 ≤
      Cₜ * ‖tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u‖^2) :
    let KL := tangentHigherSpatialCoefficientBound (fun i => (2 : ℝ)^(s+2) * B i)
    ‖u.val.1‖ + ‖periodicHigherContinuousTrace hT s u‖ + ‖u.val.2‖ ≤
      (1 + (1 + KL) * Real.sqrt Cᵤ + Real.sqrt Cₜ) * ‖tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u‖ := by
  intro KL
  let F := ‖tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u‖
  have hF : 0 ≤ F := norm_nonneg _
  have hKL : 0 ≤ KL := (norm_nonneg _).trans
    (norm_tangentHigherPhysicalTimePath_le_of_jet_bounds hT s d hx hy hd p B hB hjets)
  have hd' : ‖u.val.2‖ ≤ F + KL * ‖u.val.1‖ :=
    tangentHigherPhysical_timeDerivative_norm_le_of_jet_bounds hT s d hx hy hd p B hB hjets u
  exact real_sum_of_squared_estimates hF hKL hCᵤ hCₜ hᵤ hₜ hd'

end DufetelleMath.MathematicalFinance
