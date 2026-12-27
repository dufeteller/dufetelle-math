/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

/-! Uniform Taylor remainders for continuous curves and Lipschitz derivatives. -/

open Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A uniform scalar quadratic remainder makes the pointwise linear
responses a continuous-curve Fréchet derivative. -/
theorem exists_hasFDerivAt_continuousMap_of_pointwise_remainder
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace ι] [CompactSpace ι]
    (F : E → C(ι,ℝ)) (x : E) (D : ι → E →ₗ[ℝ] ℝ)
    {r K L : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hBound : ∀ t k, |D t k| ≤ L*‖k‖)
    (hError : ∀ k, ‖k‖ < r → ∀ t, |F (x+k) t-F x t-D t k| ≤ K*‖k‖^2) :
    ∃ D₀ : E →L[ℝ] C(ι,ℝ), (∀ k t, D₀ k t = D t k) ∧ ‖D₀‖ ≤ L ∧ HasFDerivAt F D₀ x ∧
      ∀ k, ‖k‖ < r → ‖F (x+k)-F x-D₀ k‖ ≤ K*‖k‖^2 := by
  let step := fun n : ℕ => 1/((n : ℝ)+1)
  have hstep (n : ℕ) : 0 < step n := by dsimp only [step]; positivity
  have hstep₀ : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hCont (k : E) : Continuous (fun t => D t k) := by
    let Q (n : ℕ) : C(ι,ℝ) := (step n)⁻¹ • (F (x+step n • k)-F x)
    have hQ : TendstoUniformly (fun n t => Q n t) (fun t => D t k) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hRad : Tendsto (fun n => step n*‖k‖) atTop (𝓝 0) :=
        by simpa only [zero_mul] using hstep₀.mul_const ‖k‖
      have hErr : Tendsto (fun n => step n*(K*‖k‖^2)) atTop (𝓝 0) :=
        by simpa only [zero_mul] using hstep₀.mul_const (K*‖k‖^2)
      filter_upwards [hRad.eventually_lt_const hr,hErr.eventually_lt_const hε] with n hn hnε t
      have hSmall : ‖step n • k‖ < r := by simpa only [norm_smul,Real.norm_of_nonneg (hstep n).le] using hn
      have hScale : D t (step n • k) = step n*D t k := (D t).map_smul _ _
      have he := hError (step n • k) hSmall t
      rw [hScale,norm_smul,Real.norm_of_nonneg (hstep n).le] at he
      have hQEq : Q n t-D t k = (step n)⁻¹*(F (x+step n • k) t-F x t-step n*D t k) := by
        change (step n)⁻¹*(F (x+step n • k) t-F x t)-D t k = _
        field_simp [(hstep n).ne']
      rw [Real.dist_eq,abs_sub_comm,hQEq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (hstep n).le)]
      refine ((mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (hstep n).le)).trans_eq ?_).trans_lt hnε
      field_simp [(hstep n).ne']
    exact hQ.continuous (Frequently.of_forall (fun n => (Q n).continuous))
  let DL : E →ₗ[ℝ] C(ι,ℝ) :=
    { toFun := fun k => ⟨fun t => D t k,hCont k⟩
      map_add' := fun k l => by ext t; exact (D t).map_add k l
      map_smul' := fun c k => by ext t; exact (D t).map_smul c k }
  have hDL (k : E) : ‖DL k‖ ≤ L*‖k‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).mpr (fun t => hBound t k)
  let D₀ := DL.mkContinuous L hDL
  have hEq (k : E) (t : ι) : D₀ k t = D t k := rfl
  have hRem (k : E) (hk : ‖k‖ < r) : ‖F (x+k)-F x-D₀ k‖ ≤ K*‖k‖^2 :=
    (ContinuousMap.norm_le _ (mul_nonneg hK (sq_nonneg _))).mpr (fun t => hError k hk t)
  refine ⟨D₀,hEq,DL.mkContinuous_norm_le hL hDL,?_,hRem⟩
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : Tendsto (fun y : E => ‖y-x‖) (𝓝 x) (𝓝 0) := by
    have hC := ((continuous_id.sub (continuous_const (y := x))).norm).continuousAt (x := x)
    change Tendsto (fun y : E => ‖y-x‖) (𝓝 x) (𝓝 ‖x-x‖) at hC
    simpa only [sub_self,norm_zero] using hC
  have hδ' : Tendsto (fun y : E => K*‖y-x‖) (𝓝 x) (𝓝 0) :=
    by simpa only [mul_zero] using hδ.const_mul K
  filter_upwards [hδ.eventually_lt_const hr,hδ'.eventually_lt_const hε] with y hy hyε
  have he := hRem (y-x) hy
  rw [show x+(y-x) = y by abel] at he
  refine he.trans ?_
  exact (show K*‖y-x‖^2 = (K*‖y-x‖)*‖y-x‖ by ring).le.trans
    (mul_le_mul_of_nonneg_right hyε.le (norm_nonneg _))

/-- A local Lipschitz bound controls the norm of a pointwise response
identified by a quadratic Taylor remainder. -/
theorem abs_linearResponse_le_of_quadratic_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (x : E) (D : E →ₗ[ℝ] ℝ) {r K L : ℝ} (hr : 0 < r)
    (hLip : ∀ k, ‖k‖ < r → |F (x+k)-F x| ≤ L*‖k‖)
    (hError : ∀ k, ‖k‖ < r → |F (x+k)-F x-D k| ≤ K*‖k‖^2) (k : E) :
    |D k| ≤ L*‖k‖ := by
  let step := fun n : ℕ => 1/((n : ℝ)+1)
  have hs (n : ℕ) : 0 < step n := by dsimp only [step]; positivity
  have hstep : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRad : Tendsto (fun n => step n*‖k‖) atTop (𝓝 0) :=
    by simpa only [zero_mul] using hstep.mul_const ‖k‖
  have hErr : Tendsto (fun n => L*‖k‖+step n*(K*‖k‖^2)) atTop (𝓝 (L*‖k‖)) := by
    simpa only [zero_mul,add_zero] using (hstep.mul_const (K*‖k‖^2)).const_add (L*‖k‖)
  refine ge_of_tendsto hErr ?_
  filter_upwards [hRad.eventually_lt_const hr] with n hn
  have hSmall : ‖step n • k‖ < r := by simpa only [norm_smul,Real.norm_of_nonneg (hs n).le] using hn
  have hl := hLip (step n • k) hSmall
  have he := hError (step n • k) hSmall
  have hTriangle : |D (step n • k)| ≤ |F (x+step n • k)-F x|+|F (x+step n • k)-F x-D (step n • k)| := by
    have h := abs_sub (F (x+step n • k)-F x) (F (x+step n • k)-F x-D (step n • k))
    convert h using 2
    ring
  have hB := hTriangle.trans (add_le_add hl he)
  rw [show D (step n • k) = step n*D k from D.map_smul _ _,abs_mul,abs_of_nonneg (hs n).le,
    norm_smul,Real.norm_of_nonneg (hs n).le] at hB
  exact le_of_mul_le_mul_left (hB.trans_eq (by ring)) (hs n)

/-- A uniform quadratic Taylor estimate on a ball controls the
Lipschitz modulus of the derivative on the concentric quarter ball. -/
theorem norm_linearResponse_sub_le_of_uniform_quadratic_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (D : E → E →L[ℝ] F) (c : E) {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hError : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R,
      ‖f y-f x-D x (y-x)‖ ≤ K*‖y-x‖^2)
    {x y : E} (hx : x ∈ Metric.closedBall c (R/4)) (hy : y ∈ Metric.closedBall c (R/4)) :
    ‖D y-D x‖ ≤ 6*K*‖y-x‖ := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hx hy
  have hx' : x ∈ Metric.ball c R := by rw [Metric.mem_ball,dist_eq_norm]; linarith only [hx,hR]
  have hy' : y ∈ Metric.ball c R := by rw [Metric.mem_ball,dist_eq_norm]; linarith only [hy,hR]
  by_cases hxy : y = x
  · simp [hxy]
  let r := ‖y-x‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hSize : r ≤ R/2 := by
    have he : y-x = (y-c)-(x-c) := by abel
    dsimp only [r]
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith only [hx,hy])
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro k
  by_cases hk : k = 0
  · simp [hk]
  let s := r/‖k‖
  let h := s • k
  have hs : 0 < s := div_pos hr (norm_pos_iff.mpr hk)
  have hNorm : ‖h‖ = r := by
    rw [show h = s • k from rfl,norm_smul,Real.norm_of_nonneg hs.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hk)
  have hTop : y+h ∈ Metric.ball c R := by
    rw [Metric.mem_ball,dist_eq_norm,show y+h-c = (y-c)+h by abel]
    exact (norm_add_le _ _).trans_lt (by rw [hNorm]; linarith only [hy,hSize,hR])
  let error := fun x y => f y-f x-D x (y-x)
  have hEq : (D y-D x) h = error x (y+h)-error x y-error y (y+h) := by
    have hA : y+h-x = (y-x)+h := by abel
    have hB : y+h-y = h := by abel
    dsimp only [error]
    rw [sub_apply,hA,hB,map_add]
    abel
  have hDist : ‖y+h-x‖ ≤ 2*r := by
    rw [show y+h-x = (y-x)+h by abel]
    exact (norm_add_le _ _).trans_eq (by rw [hNorm]; change r+r = _; ring)
  have hXTop : ‖error x (y+h)‖ ≤ K*(2*r)^2 :=
    (hError x hx' (y+h) hTop).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hDist 2) hK)
  have hXY : ‖error x y‖ ≤ K*r^2 := hError x hx' y hy'
  have hYTop : ‖error y (y+h)‖ ≤ K*r^2 := by
    simpa only [error,show y+h-y = h by abel,hNorm] using hError y hy' (y+h) hTop
  have hQ : ‖(D y-D x) h‖ ≤ 6*K*r^2 := by
    rw [hEq]
    exact ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hXTop hXY)) hYTop)).trans_eq (by ring)
  have hScale : s*(6*K*r*‖k‖) = 6*K*r^2 := by
    dsimp only [s]
    field_simp [norm_ne_zero_iff.mpr hk]
  change ‖(D y-D x) k‖ ≤ 6*K*r*‖k‖
  rw [show h = s • k from rfl,map_smul,norm_smul,Real.norm_of_nonneg hs.le] at hQ
  exact le_of_mul_le_mul_left (hQ.trans_eq hScale.symm) hs

end DufetelleMath.Analysis
