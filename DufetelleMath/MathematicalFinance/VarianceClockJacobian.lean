/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockCausalL2Inverse
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.ContinuousMap.Units

/-! Invertibility of a variance-clock Jacobian with its nonzero diagonal. -/

open MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

private noncomputable def mulContinuousL2 {T : ℝ} (d : C(Icc (0 : ℝ) T,ℝ)) :
    Lp ℝ 2 (varianceClockTimeMeasure T) →L[ℝ] Lp ℝ 2 (varianceClockTimeMeasure T) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (varianceClockTimeMeasure T) ∞ 2 2
    (ContinuousMap.toLp ∞ (varianceClockTimeMeasure T) ℝ d)

private theorem mulContinuousL2_coe {T : ℝ} (d : C(Icc (0 : ℝ) T,ℝ))
    (k : Lp ℝ 2 (varianceClockTimeMeasure T)) :
    (mulContinuousL2 d k : Icc (0 : ℝ) T → ℝ) =ᵐ[varianceClockTimeMeasure T] fun t => d t*k t := by
  let ν := varianceClockTimeMeasure T
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (ContinuousMap.toLp (E := ℝ) ∞ ν ℝ d) k
  filter_upwards [h,ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) ν d] with t ht hd
  change mulContinuousL2 d k t = (ContinuousMap.toLp ∞ ν ℝ d) t*k t at ht
  rw [ht,hd]

private theorem mulContinuousL2_apply_toLp {T : ℝ} (d k : C(Icc (0 : ℝ) T,ℝ)) :
    let e := ContinuousMap.toLp (E := ℝ) 2 (varianceClockTimeMeasure T) ℝ
    mulContinuousL2 d (e k) = e (d*k) := by
  intro e
  apply Lp.ext
  filter_upwards [mulContinuousL2_coe d (e k),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (varianceClockTimeMeasure T) k,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (varianceClockTimeMeasure T) (d*k)] with t hd hk hdk
  rw [hd,hk,hdk,ContinuousMap.mul_apply]

private theorem mulContinuousL2_inverse {T : ℝ} (a a' : C(Icc (0 : ℝ) T,ℝ))
    (ha : ∀ t, a t*a' t = 1) :
    Function.LeftInverse (mulContinuousL2 a') (mulContinuousL2 a) ∧
      Function.RightInverse (mulContinuousL2 a') (mulContinuousL2 a) := by
  refine ⟨?_,?_⟩
  · intro k
    apply Lp.ext
    filter_upwards [mulContinuousL2_coe a' (mulContinuousL2 a k),mulContinuousL2_coe a k] with t h₁ h₂
    rw [h₁,h₂,← mul_assoc,mul_comm (a' t),ha,one_mul]
  · intro k
    apply Lp.ext
    filter_upwards [mulContinuousL2_coe a (mulContinuousL2 a' k),mulContinuousL2_coe a' k] with t h₁ h₂
    rw [h₁,h₂,← mul_assoc,ha,one_mul]

/-- A nonvanishing continuous diagonal plus a causally bounded occupation
differential gives an invertible L² Jacobian extending the continuous one. -/
theorem exists_varianceClock_causalL2_jacobian
    {T : ℝ} (hT : 0 ≤ T) (a b : C(Icc (0 : ℝ) T,ℝ))
    (ha : ∀ t, a t ≠ 0) (D : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ k t, |D k t| ≤ K*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2)) :
    let ν := varianceClockTimeMeasure T
    let P := C(Icc (0 : ℝ) T,ℝ)
    let H := Lp ℝ 2 ν
    let e := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
    ∃ (J : H ≃L[ℝ] H) (F : P ≃L[ℝ] P), (∀ k, F k = a*k+b*D k) ∧ (∀ k, J (e k) = e (F k)) ∧
      ∀ k, J.symm (e k) = e (F.symm k) := by
  intro ν P H e
  let a' : P := ⟨fun t => (a t)⁻¹,a.continuous.inv₀ ha⟩
  have hOne (t : Icc (0 : ℝ) T) : a t*a' t = 1 := mul_inv_cancel₀ (ha t)
  have hOne' : a*a' = (1 : P) := ContinuousMap.ext hOne
  let c := a'*b
  let N := (ContinuousLinearMap.mul ℝ P c).comp D
  have hN (k : P) : N k = c*D k := rfl
  have hNB (k : P) (t : Icc (0 : ℝ) T) :
      |N k t| ≤ (‖c‖*K)*Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),(k (projIcc 0 T hT s))^2) := by
    rw [hN,ContinuousMap.mul_apply,abs_mul,mul_assoc]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm t)
      (hBound k t) (abs_nonneg _) (norm_nonneg _)
  obtain ⟨A,JN,FN,_,hA,hJN,hFN,_⟩ := exists_varianceClock_causalL2_feedback_inverse hT N
    (mul_nonneg (norm_nonneg _) hK) hNB
  have hJNE (k : P) : JN (e k) = e (FN k) := by
    rw [hJN,hFN,map_add,hA]
  obtain ⟨hL,hR⟩ := mulContinuousL2_inverse a a' hOne
  let JC := ContinuousLinearEquiv.equivOfInverse (mulContinuousL2 a) (mulContinuousL2 a') hL hR
  let ma := ContinuousLinearMap.mul ℝ P a
  let ma' := ContinuousLinearMap.mul ℝ P a'
  let FC := ContinuousLinearEquiv.equivOfInverse ma ma'
    (fun k => by change a'*(a*k) = k; rw [← mul_assoc,mul_comm a',hOne',one_mul])
    (fun k => by change a*(a'*k) = k; rw [← mul_assoc,hOne',one_mul])
  let J := JN.trans JC
  let F := FN.trans FC
  have hF (k : P) : F k = a*k+b*D k := by
    change a*FN k = _
    rw [hFN,hN,mul_add,← mul_assoc a c,show a*c = b from by
      change a*(a'*b) = b
      rw [← mul_assoc,hOne',one_mul]
    ]
  have hJ (k : P) : J (e k) = e (F k) := by
    change mulContinuousL2 a (JN (e k)) = e (a*FN k)
    rw [hJNE,mulContinuousL2_apply_toLp]
  refine ⟨J,F,hF,hJ,fun k => J.injective ?_⟩
  rw [J.apply_symm_apply,hJ,F.apply_symm_apply]

end DufetelleMath.MathematicalFinance
