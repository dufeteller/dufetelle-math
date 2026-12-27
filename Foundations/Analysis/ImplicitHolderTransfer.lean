/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Quantitative estimates for the differential in a conditional implicit transfer. -/

open Set MeasureTheory
open scoped Topology ContDiff

namespace DufetelleMath.Analysis

variable {D X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A (C^1) equation with invertible state differential defines a local
(C^1) branch, with local uniqueness and the usual differential formula. -/
theorem exists_contDiffAt_implicitTransfer [CompleteSpace D] [CompleteSpace X] [CompleteSpace Y]
    (f : D × X → Y) (p : D × X) (hf : ContDiffAt ℝ 1 f p)
    (hA : ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ D X)).IsInvertible) :
    let A := (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ D X)
    let G := (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ D X)
    ∃ u : D → X, u p.1 = p.2 ∧ ContDiffAt ℝ 1 u p.1 ∧
      (∀ᶠ d in 𝓝 p.1, f (d,u d) = f p) ∧
      (∀ᶠ q in 𝓝 p, f q = f p ↔ u q.1 = q.2) ∧
      HasFDerivAt u (-A.inverse.comp G) p.1 := by
  intro A G
  have h₁ : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  refine ⟨hf.implicitFunction h₁ hA, hf.implicitFunction_apply_self h₁ hA,
    hf.contDiffAt_implicitFunction h₁ hA, hf.eventually_apply_implicitFunction h₁ hA,
    hf.eventually_apply_eq_iff_implicitFunction h₁ hA, ?_⟩
  simpa only [A, G, ContinuousLinearMap.neg_comp] using
    (hf.hasStrictFDerivAt_implicitFunction h₁ hA).hasFDerivAt

/-- A local constant residual gives the differentiated equation for
the state and data partial differentials. -/
theorem implicitTransfer_derivative_equation
    {f : D × X → Y} {u : D → X} {d : D} {F : (D × X) →L[ℝ] Y} {U : D →L[ℝ] X}
    (hf : HasFDerivAt f F (d,u d)) (hu : HasFDerivAt u U d)
    (hsol : ∀ᶠ e in 𝓝 d, f (e,u e) = f (d,u d)) :
    (F.comp (ContinuousLinearMap.inr ℝ D X)).comp U =
      -(F.comp (ContinuousLinearMap.inl ℝ D X)) := by
  have hcurve := (hasFDerivAt_id (𝕜 := ℝ) d).prodMk hu
  have hcomp := hf.comp d hcurve
  have hconst : HasFDerivAt (fun e => f (e,u e)) (0 : D →L[ℝ] Y) d :=
    (hasFDerivAt_const (f (d,u d)) d).congr_of_eventuallyEq hsol
  have hzero := hcomp.unique hconst
  ext e
  have he : F (e,U e) = 0 :=
    congrArg (fun A : D →L[ℝ] Y => A e) hzero
  change F (0,U e) = -F (e,0)
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact he

/-- A bounded inverse of the state differential controls the derivative
of an implicit branch from the differentiated equation. -/
theorem norm_implicitDerivative_le (A : X →L[ℝ] Y) (hA : A.IsInvertible)
    (F : D →L[ℝ] Y) (U : D →L[ℝ] X) (hU : A.comp U = -F)
    {B L : ℝ} (hB : ‖A.inverse‖ ≤ B) (hL : ‖F‖ ≤ L) :
    ‖U‖ ≤ B * L := by
  have he : U = A.inverse.comp (-F) := by
    rw [← hU, ← ContinuousLinearMap.comp_assoc, hA.inverse_comp_self, ContinuousLinearMap.id_comp]
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_neg]
  exact mul_le_mul hB hL (norm_nonneg _) ((norm_nonneg _).trans hB)

/-- Subtract the two differentiated implicit equations and apply the
inverse at the first point. The defect contains one variation of each
partial differential. -/
theorem norm_implicitDerivative_sub_le
    (A C : X →L[ℝ] Y) (hA : A.IsInvertible)
    (F G : D →L[ℝ] Y) (U V : D →L[ℝ] X)
    (hU : A.comp U = -F) (hV : C.comp V = -G) {B : ℝ} (hB : ‖A.inverse‖ ≤ B) :
    ‖U - V‖ ≤ B * (‖F-G‖ + ‖A-C‖ * ‖V‖) := by
  let defect : D →L[ℝ] Y := -(F-G) - (A-C).comp V
  have hdefect : A.comp (U-V) = defect := by
    ext e
    have hu : A (U e) = -F e := congrArg (fun u : D →L[ℝ] Y => u e) hU
    have hv : C (V e) = -G e := congrArg (fun u : D →L[ℝ] Y => u e) hV
    change A ((U-V) e) = defect e
    simp only [defect, sub_apply, neg_apply,
      ContinuousLinearMap.comp_apply, map_sub, hu, hv]
    abel
  have he : U-V = A.inverse.comp defect := by
    rw [← hdefect, ← ContinuousLinearMap.comp_assoc, hA.inverse_comp_self, ContinuousLinearMap.id_comp]
  rw [he]
  have hD : ‖defect‖ ≤ ‖F-G‖ + ‖A-C‖ * ‖V‖ := by
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_neg (F-G)).le (ContinuousLinearMap.opNorm_comp_le _ _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hB hD (norm_nonneg _) ((norm_nonneg _).trans hB))

/-- Under the Hölder modulus of the full differential and a graph
Lipschitz bound of `1+K`, the derivative modulus has the exact factor
`2 B M (1+K)^(1+α)`. -/
theorem norm_implicitDerivative_sub_le_holder
    (A C : X →L[ℝ] Y) (hA : A.IsInvertible)
    (F G : D →L[ℝ] Y) (U V : D →L[ℝ] X)
    (hU : A.comp U = -F) (hV : C.comp V = -G)
    {B M K α r d : ℝ} (hB : ‖A.inverse‖ ≤ 2*B) (hM : 0 ≤ M)
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hK : ‖V‖ ≤ K) (hLip : r ≤ (1+K)*d)
    (hAC : ‖A-C‖ ≤ M*r^α) (hFG : ‖F-G‖ ≤ M*r^α) :
    ‖U-V‖ ≤ 2*B*M*(1+K)^(1+α)*d^α := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have hS : 0 < 1+K := by linarith only [hK₀]
  have hB₀ : 0 ≤ 2*B := (norm_nonneg _).trans hB
  have hR : 0 ≤ M*r^α := mul_nonneg hM (Real.rpow_nonneg hr _)
  have hpower := Real.rpow_le_rpow hr hLip hα
  calc
    _ ≤ 2*B * (‖F-G‖ + ‖A-C‖ * ‖V‖) :=
      norm_implicitDerivative_sub_le A C hA F G U V hU hV hB
    _ ≤ 2*B * (M*r^α + (M*r^α)*K) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hFG (mul_le_mul hAC hK (norm_nonneg _) hR)) hB₀
    _ = (2*B*M*(1+K))*r^α := by ring
    _ ≤ (2*B*M*(1+K))*((1+K)*d)^α :=
      mul_le_mul_of_nonneg_left hpower
        (mul_nonneg (mul_nonneg hB₀ hM) hS.le)
    _ = _ := by rw [Real.mul_rpow hS.le hd, Real.rpow_add hS, Real.rpow_one]; ring

/-- A Hölder derivative bound along a segment gives a first-order remainder
with the factor `1/(1+α)`. -/
theorem norm_first_order_holder_segment_remainder_le
    [CompleteSpace Y] (f : X → Y) (df : ℝ → X →L[ℝ] Y) (x v : X)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (df t) (x + t • v))
    (hc : ContinuousOn df (Icc 0 1)) {α M : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖df t - df 0‖ ≤ M*‖t • v‖^α) :
    ‖f (x+v) - f x - df 0 v‖ ≤ M*‖v‖^(1+α)/(1+α) := by
  let g (t : ℝ) := f (x+t • v) - t • df 0 v
  let g' (t : ℝ) := (df t - df 0) v
  have hg (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g (g' t) t := by
    have hline : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
    have hsub : HasDerivAt (fun r : ℝ => r • df 0 v) (df 0 v) t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (df 0 v)
    exact ((hf t ht).comp_hasDerivAt t hline).sub hsub
  have hInt : IntervalIntegrable g' volume 0 1 :=
    ((hc.sub continuousOn_const).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hg) hInt
  have he : (∫ t in (0 : ℝ)..1, g' t) = f (x+v) - f x - df 0 v := by
    rw [hFTC]
    simp only [g, one_smul, zero_smul, add_zero, sub_zero]
    abel
  let K := M*‖v‖^(1+α)
  have hIntR : IntervalIntegrable (fun t : ℝ => K*t^α) volume 0 1 :=
    ((Real.continuous_rpow_const hα).const_mul K).intervalIntegrable _ _
  rw [← he]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hIntR).trans_eq ?_
  · apply ae_of_all
    intro t ht
    have hseg := Ioc_subset_Icc_self ht
    have hnorm : ‖t • v‖ = t*‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    calc
      ‖g' t‖ ≤ ‖df t - df 0‖*‖v‖ := (df t - df 0).le_opNorm v
      _ ≤ (M*‖t • v‖^α)*‖v‖ := mul_le_mul_of_nonneg_right (hbound t hseg) (norm_nonneg v)
      _ = K*t^α := by
        rw [hnorm, Real.mul_rpow ht.1.le (norm_nonneg v)]
        unfold K
        rw [Real.rpow_add' (norm_nonneg v) (by positivity : (1 : ℝ) + α ≠ 0), Real.rpow_one]
        ring
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith only [hα]))]
    rw [Real.one_rpow, Real.zero_rpow (by positivity : α + 1 ≠ 0), sub_zero]
    unfold K
    ring

end DufetelleMath.Analysis
