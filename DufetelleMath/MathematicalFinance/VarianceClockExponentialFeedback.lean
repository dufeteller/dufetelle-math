/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CausalVarianceCurve
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Exponential coordinates and the causal derivative bound for variance-clock feedback. -/

open Set Filter
open scoped Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

/-- The time exponential is a continuous linear change of coordinates
between the uniform and exponentially weighted curve formulations. -/
noncomputable def varianceCurveExpScaleEquiv {T : ℝ} (rate : ℝ) :
    C(Icc (0 : ℝ) T,ℝ) ≃L[ℝ] C(Icc (0 : ℝ) T,ℝ) where
  toFun := varianceCurveExpScale rate
  invFun := varianceCurveExpScale (-rate)
  left_inv := fun u => by simpa only [neg_neg] using varianceCurveExpScale_cancel (-rate) u
  right_inv := varianceCurveExpScale_cancel rate
  map_add' := fun u v => by
    ext t
    simp only [varianceCurveExpScale_apply,ContinuousMap.add_apply,mul_add]
  map_smul' := fun c u => by
    ext t
    simp only [varianceCurveExpScale_apply,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  continuous_toFun := continuous_varianceCurveExpScale rate
  continuous_invFun := continuous_varianceCurveExpScale (-rate)

/-- The derivative in the height argument inherits the contraction
coefficient of the causal update in exponential coordinates. -/
theorem norm_varianceClock_weighted_feedback_le
    {T : ℝ} (hT : 0 ≤ T)
    (Φ : C(Icc (0 : ℝ) T,ℝ) × C(Icc (0 : ℝ) T,ℝ) → C(Icc (0 : ℝ) T,ℝ))
    (g u : C(Icc (0 : ℝ) T,ℝ))
    (DΦ : C(Icc (0 : ℝ) T,ℝ) × C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ))
    (hDeriv : HasFDerivAt Φ DΦ (g,u)) {K rate r : ℝ} (hK : 0 ≤ K) (hRate : 0 < rate) (hr : 0 < r)
    (hCausal : ∀ v, ‖v-u‖ < r → ∀ t : Icc (0 : ℝ) T, |Φ (g,v) t-Φ (g,u) t| ≤ K*
      Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (v (projIcc 0 T hT s)-u (projIcc 0 T hT s))^2)) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    let S := (varianceCurveExpScaleEquiv (T := T) (-rate)).toContinuousLinearMap
    let B := (varianceCurveExpScaleEquiv (T := T) rate).toContinuousLinearMap
    ‖S.comp (DΦ.comp ((ContinuousLinearMap.inr ℝ P P).comp B))‖ ≤ K/Real.sqrt (2*rate) := by
  intro P S B
  have hBS (f : P) : B (S f) = f := by
    change varianceCurveExpScale rate (varianceCurveExpScale (-rate) f) = f
    exact varianceCurveExpScale_cancel rate f
  have hSB (f : P) : S (B f) = f := by
    change varianceCurveExpScale (-rate) (varianceCurveExpScale rate f) = f
    simpa only [neg_neg] using varianceCurveExpScale_cancel (-rate) f
  let w₀ := S u
  let Γ := fun w : P => S (Φ (g,B w))
  let In := (ContinuousLinearMap.inr ℝ P P).comp B
  have hIn : HasFDerivAt (fun w : P => (g,B w)) In w₀ := by
    have hEq : In = (0 : P →L[ℝ] P).prod B := by ext w <;> rfl
    rw [hEq]
    exact (hasFDerivAt_const (x := w₀) g).prodMk B.hasFDerivAt
  have hΦ : HasFDerivAt Φ DΦ (g,B w₀) := by
    change HasFDerivAt Φ DΦ (g,B (S u))
    rwa [hBS]
  have hΓ : HasFDerivAt Γ (S.comp (DΦ.comp In)) w₀ :=
    S.hasFDerivAt.comp w₀ (hΦ.comp w₀ hIn)
  have hNear : ∀ᶠ w : P in 𝓝 w₀, ‖B w-u‖ < r := by
    have hC := ((B.continuous.sub (continuous_const (y := u))).norm).continuousAt (x := w₀)
    change Tendsto (fun w : P => ‖B w-u‖) (𝓝 w₀) (𝓝 ‖B (S u)-u‖) at hC
    rw [hBS,sub_self,norm_zero] at hC
    exact hC.eventually_lt_const hr
  refine hΓ.le_of_lip' (div_nonneg hK (Real.sqrt_nonneg _)) (hNear.mono (fun w hw => ?_))
  have h := norm_varianceCurveExpScale_sub_le hT hK hRate (hCausal (B w) hw)
  change ‖S (Φ (g,B w))-S (Φ (g,u))‖ ≤ (K/Real.sqrt (2*rate))*‖S (B w)-S u‖ at h
  change ‖S (Φ (g,B w))-S (Φ (g,B (S u)))‖ ≤ _
  rw [hBS]
  rw [hSB] at h
  exact h

end DufetelleMath.MathematicalFinance
