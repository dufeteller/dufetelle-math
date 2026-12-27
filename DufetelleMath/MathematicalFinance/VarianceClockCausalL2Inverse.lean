/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockCausalL2Extension
import DufetelleMath.MathematicalFinance.VarianceClockExponentialFeedback
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-! Inversion of causal variance-clock feedback on the whole L² time horizon. -/

open Set MeasureTheory
open scoped ENNReal Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem exists_varianceClock_continuous_feedback_inverse
    {T : ℝ} (hT : 0 ≤ T) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    ∃ F : P ≃L[ℝ] P, ∀ k, F k = k+D k := by
  intro P
  let rate : ℝ := K^2+1
  have hRate : 0 < rate := by dsimp only [rate]; positivity
  let S := varianceCurveExpScaleEquiv (T := T) (-rate)
  let B := S.symm
  let Q := S.toContinuousLinearMap.comp (D.comp B.toContinuousLinearMap)
  have hQT : ‖Q‖ ≤ K/Real.sqrt (2*rate) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK (Real.sqrt_nonneg _))
    intro k
    have h := norm_varianceCurveExpScale_sub_le hT hK hRate
      (u := B k) (v := 0) (f := D (B k)) (g := 0)
      (fun t => by simpa only [ContinuousMap.zero_apply,sub_zero] using hBound (B k) t)
    change ‖S (D (B k))-S 0‖ ≤ _*‖S (B k)-S 0‖ at h
    rw [map_zero,sub_zero,sub_zero,S.apply_symm_apply] at h
    exact h
  have hLT : K/Real.sqrt (2*rate) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.2 (by positivity))]
    calc
      K = Real.sqrt (K^2) := (Real.sqrt_sq hK).symm
      _ < Real.sqrt (2*rate) := Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp only [rate]; nlinarith [sq_nonneg K])
  have hU : IsUnit ((1 : P →L[ℝ] P)+Q) := by
    have hn : ‖-Q‖ < 1 := by rw [ContinuousLinearMap.opNorm_neg]; exact hQT.trans_lt hLT
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (x := -Q) hn
  obtain ⟨J,hJ⟩ := hU
  let F := (S.trans (ContinuousLinearEquiv.ofUnit J)).trans B
  refine ⟨F,fun k => ?_⟩
  change B ((J : P →L[ℝ] P) (S k)) = k+D k
  rw [hJ,add_apply,one_apply_eq_self,map_add]
  change B (S k)+B (S (D (B (S k)))) = _
  rw [S.symm_apply_apply,S.symm_apply_apply]

/-- Causal feedback with a prefix-energy bound has a bounded inverse on
L². The inverse agrees with continuous-curve inversion on continuous shocks. -/
theorem exists_varianceClock_causalL2_feedback_inverse
    {T : ℝ} (hT : 0 ≤ T) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) :
    let ν := varianceClockTimeMeasure T
    let P := C(Icc (0 : ℝ) T,ℝ)
    let H := Lp ℝ 2 ν
    let e := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
    ∃ (A : H →L[ℝ] P) (J : H ≃L[ℝ] H) (F : P ≃L[ℝ] P), ‖A‖ ≤ K ∧
      (∀ k, A (e k) = D k) ∧ (∀ f, J f = f+e (A f)) ∧
      (∀ k, F k = k+D k) ∧ (∀ k, J.symm (e k) = e (F.symm k)) := by
  intro ν P H e
  obtain ⟨A,hAK,hA⟩ := exists_varianceClock_causalL2_extension hT D hK hBound
  obtain ⟨F,hF⟩ := exists_varianceClock_continuous_feedback_inverse hT D hK hBound
  let Aj : H →L[ℝ] H := 1+e.comp A
  let Inv : H →L[ℝ] H := 1-(e.comp (F.symm.toContinuousLinearMap.comp A))
  have hX (f : H) : A f-F.symm (A f) = D (F.symm (A f)) := by
    have h := hF (F.symm (A f))
    rw [F.apply_symm_apply] at h
    nth_rewrite 1 [h]
    abel
  have hInv (f : H) : Inv f = f-e (F.symm (A f)) := rfl
  have hAj (f : H) : Aj f = f+e (A f) := rfl
  have hLeft : Function.LeftInverse Inv Aj := by
    intro f
    rw [hInv,hAj,map_add,hA,← hF,F.symm_apply_apply,add_sub_cancel_right]
  have hRight : Function.RightInverse Inv Aj := by
    intro f
    rw [hAj,hInv,map_sub,hA,← hX,sub_sub_cancel,sub_add_cancel]
  let J := ContinuousLinearEquiv.equivOfInverse Aj Inv hLeft hRight
  refine ⟨A,J,F,hAK,hA,hAj,hF,?_⟩
  intro k
  apply J.injective
  rw [J.apply_symm_apply,show J (e (F.symm k)) = Aj (e (F.symm k)) from rfl,
    hAj,hA,← map_add,← hF,F.apply_symm_apply]

end DufetelleMath.MathematicalFinance
