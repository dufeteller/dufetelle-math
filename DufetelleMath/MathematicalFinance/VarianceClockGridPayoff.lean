/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockSmoothPathPrice
import Mathlib.Analysis.Normed.Operator.Mul

/-! Deterministic Taylor bounds for finite-grid payoffs of a transformed path. -/

open Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- A smooth payoff of finitely many transformed fixings has the path
derivative and uniform Taylor bounds needed for the variance-clock price. -/
theorem varianceClock_grid_payoff_taylor
    {T : ℝ} {ι : Type*} [Fintype ι] (fixing : ι → Icc (0 : ℝ) T)
    (G G' : ℝ → ℝ) (hG : Continuous G) (hG' : Continuous G')
    {H J : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hGB : ∀ z, |G' z| ≤ H) (hGL : ∀ z x, |G z-G x| ≤ H*|z-x|)
    (hGQ : ∀ x z, |G z-G x-G' x*(z-x)| ≤ J*(z-x)^2)
    (pay : (ι → ℝ) → ℝ) (Dpay : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    {B L K : ℝ} (hp : Continuous pay) (hDp : Continuous Dpay) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hB : ∀ x, |pay x| ≤ B) (hD : ∀ x, ‖Dpay x‖ ≤ L)
    (hLip : ∀ x z, |pay x-pay z| ≤ L*‖x-z‖)
    (hTaylor : ∀ x z, |pay z-pay x-Dpay x (z-x)| ≤ K*‖z-x‖^2) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    let F := fun (x : P) (i : ι) => G (x (fixing i))
    let payPath := pay ∘ F
    ∃ DPath : P → P →L[ℝ] ℝ, Continuous payPath ∧ Continuous DPath ∧
      (∀ x k, DPath x k = Dpay (F x) (fun i => G' (x (fixing i))*k (fixing i))) ∧
      (∀ x, |payPath x| ≤ B) ∧ (∀ x, ‖DPath x‖ ≤ L*H) ∧
      (∀ x z, |payPath x-payPath z| ≤ (L*H)*‖x-z‖) ∧
      ∀ x z, |payPath z-payPath x-DPath x (z-x)| ≤ (K*H^2+L*J)*‖z-x‖^2 := by
  intro P F payPath
  let E := ι → ℝ
  let eval : P →L[ℝ] E := ContinuousLinearMap.pi (fun i => ContinuousMap.evalCLM ℝ (fixing i))
  let A := fun (x : P) (i : ι) => G' (x (fixing i))
  let DF := fun x : P => (ContinuousLinearMap.mul ℝ E (A x)).comp eval
  have hDf (x k : P) (i : ι) : DF x k i = G' (x (fixing i))*k (fixing i) := rfl
  have hFc : Continuous F :=
    continuous_pi (fun i => hG.comp (ContinuousMap.evalCLM ℝ (fixing i)).continuous)
  have hAc : Continuous A :=
    continuous_pi (fun i => hG'.comp (ContinuousMap.evalCLM ℝ (fixing i)).continuous)
  have hDFc : Continuous DF :=
    ((ContinuousLinearMap.compL ℝ P E E).flip eval).continuous.comp
      ((ContinuousLinearMap.mul ℝ E).continuous.comp hAc)
  let DPath := fun x => (Dpay (F x)).comp (DF x)
  have hDPath : Continuous DPath :=
    (ContinuousLinearMap.compL ℝ P E ℝ).continuous₂.comp ((hDp.comp hFc).prodMk hDFc)
  have hDF (x : P) : ‖DF x‖ ≤ H := by
    apply ContinuousLinearMap.opNorm_le_bound _ hH
    intro k
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hH (norm_nonneg _))).mpr
    intro i
    rw [hDf,norm_mul,Real.norm_eq_abs (G' (x (fixing i)))]
    exact mul_le_mul (hGB _) (k.norm_coe_le_norm _) (norm_nonneg _) hH
  have hFL (x z : P) : ‖F x-F z‖ ≤ H*‖x-z‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hH (norm_nonneg _))).mpr
    intro i
    change |G (x (fixing i))-G (z (fixing i))| ≤ _
    exact (hGL _ _).trans (mul_le_mul_of_nonneg_left ((x-z).norm_coe_le_norm _) hH)
  have hFQ (x z : P) : ‖F z-F x-DF x (z-x)‖ ≤ J*‖z-x‖^2 := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hJ (sq_nonneg _))).mpr
    intro i
    change |G (z (fixing i))-G (x (fixing i))-G' (x (fixing i))*(z (fixing i)-x (fixing i))| ≤ _
    have hS : (z (fixing i)-x (fixing i))^2 ≤ ‖z-x‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((z-x).norm_coe_le_norm _) 2
    exact (hGQ _ _).trans (mul_le_mul_of_nonneg_left hS hJ)
  refine ⟨DPath,hp.comp hFc,hDPath,fun x k => congrArg (Dpay (F x)) (funext (hDf x k)),
    fun x => hB (F x),fun x => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hD _) (hDF _) (norm_nonneg _) hL),?_ ,?_⟩
  · intro x z
    exact ((hLip (F x) (F z)).trans (mul_le_mul_of_nonneg_left (hFL x z) hL)).trans_eq (by ring)
  · intro x z
    let Δ := F z-F x
    have hEq : payPath z-payPath x-DPath x (z-x) =
        (pay (F z)-pay (F x)-Dpay (F x) Δ)+Dpay (F x) (Δ-DF x (z-x)) := by
      change pay (F z)-pay (F x)-Dpay (F x) (DF x (z-x)) = _
      simp only [map_sub]
      ring
    have h₁ : |pay (F z)-pay (F x)-Dpay (F x) Δ| ≤ K*(H*‖z-x‖)^2 :=
      (hTaylor (F x) (F z)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hFL z x) 2) hK)
    have h₂ : |Dpay (F x) (Δ-DF x (z-x))| ≤ L*(J*‖z-x‖^2) := by
      rw [← Real.norm_eq_abs]
      exact ((Dpay (F x)).le_opNorm _).trans (mul_le_mul (hD (F x)) (hFQ x z) (norm_nonneg _) hL)
    rw [hEq]
    exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
