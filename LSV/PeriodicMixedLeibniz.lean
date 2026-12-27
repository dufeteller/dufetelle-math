/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.FiniteH4Penalty
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Spatial Leibniz rules for iterated partial derivatives on the plane. -/

open scoped ContDiff

namespace LSV

/-- On a smooth field, repeated price differentiation is the iterated
ordinary derivative along the price slice. -/
theorem repeatedPartialX_eq_iteratedDeriv_slice (n : ℕ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (x y : ℝ) :
    repeatedPartialX n u (x,y) = iteratedDeriv n (fun x => u (x,y)) x := by
  induction n generalizing x with
  | zero => simp [repeatedPartialX]
  | succ n ih =>
    have e : (fun x => repeatedPartialX n u (x,y)) = iteratedDeriv n (fun x => u (x,y)) := funext ih
    rw [iteratedDeriv_succ, ← e]
    exact (smooth_slice_derivative_x _ (repeatedPartialX_smooth n u su) x y).deriv.symm

/-- On a smooth field, repeated factor differentiation is the iterated
ordinary derivative along the factor slice. -/
theorem repeatedPartialY_eq_iteratedDeriv_slice (n : ℕ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (x y : ℝ) :
    repeatedPartialY n u (x,y) = iteratedDeriv n (fun y => u (x,y)) y := by
  induction n generalizing y with
  | zero => simp [repeatedPartialY]
  | succ n ih =>
    have e : (fun y => repeatedPartialY n u (x,y)) = iteratedDeriv n (fun y => u (x,y)) := funext ih
    rw [iteratedDeriv_succ, ← e]
    exact (smooth_slice_derivative_y _ (repeatedPartialY_smooth n u su) x y).deriv.symm

/-- The order-`n` price derivative of a product of smooth fields. -/
theorem repeatedPartialX_product_pointwise (n : ℕ) (b u : ℝ × ℝ → ℝ)
    (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (x y : ℝ) :
    repeatedPartialX n (fun z => b z * u z) (x,y) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * repeatedPartialX k b (x,y) *
        repeatedPartialX (n - k) u (x,y) := by
  have cy : ContDiff ℝ ∞ (fun x : ℝ => (x,y)) := contDiff_id.prodMk contDiff_const
  have hb : ContDiffAt ℝ n (fun x => b (x,y)) x := ((sb.comp cy).of_le (by simp)).contDiffAt
  have hu : ContDiffAt ℝ n (fun x => u (x,y)) x := ((su.comp cy).of_le (by simp)).contDiffAt
  rw [repeatedPartialX_eq_iteratedDeriv_slice n _ (sb.mul su) x y]
  change iteratedDeriv n ((fun x => b (x,y)) * fun x => u (x,y)) x = _
  rw [iteratedDeriv_mul hb hu]
  simp_rw [repeatedPartialX_eq_iteratedDeriv_slice _ b sb, repeatedPartialX_eq_iteratedDeriv_slice _ u su]

/-- The order-`n` factor derivative of a product of smooth fields. -/
theorem repeatedPartialY_product_pointwise (n : ℕ) (b u : ℝ × ℝ → ℝ)
    (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (x y : ℝ) :
    repeatedPartialY n (fun z => b z * u z) (x,y) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * repeatedPartialY k b (x,y) *
        repeatedPartialY (n - k) u (x,y) := by
  have cx : ContDiff ℝ ∞ (fun y : ℝ => (x,y)) := contDiff_const.prodMk contDiff_id
  have hb : ContDiffAt ℝ n (fun y => b (x,y)) y := ((sb.comp cx).of_le (by simp)).contDiffAt
  have hu : ContDiffAt ℝ n (fun y => u (x,y)) y := ((su.comp cx).of_le (by simp)).contDiffAt
  rw [repeatedPartialY_eq_iteratedDeriv_slice n _ (sb.mul su) x y]
  change iteratedDeriv n ((fun y => b (x,y)) * fun y => u (x,y)) y = _
  rw [iteratedDeriv_mul hb hu]
  simp_rw [repeatedPartialY_eq_iteratedDeriv_slice _ b sb, repeatedPartialY_eq_iteratedDeriv_slice _ u su]

/-- Mixed derivatives of a product with the two coordinate-wise binomial
factors. Each summand uses only the derivatives present in the two jets. -/
theorem mixedPartial_product (m n : ℕ) (b u : ℝ × ℝ → ℝ)
    (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (z : ℝ × ℝ) :
    mixedPartial (m,n) (fun w => b w * u w) z =
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (m + 1),
        ((m.choose i : ℝ) * (n.choose j : ℝ)) * mixedPartial (i,j) b z *
          mixedPartial (m - i,n - j) u z := by
  let piece (j : ℕ) (w : ℝ × ℝ) :=
    (n.choose j : ℝ) * (repeatedPartialY j b w * repeatedPartialY (n - j) u w)
  have sy (j : ℕ) : ContDiff ℝ ∞ (piece j) := contDiff_const.mul
    ((repeatedPartialY_smooth j b sb).mul (repeatedPartialY_smooth (n - j) u su))
  have hy : repeatedPartialY n (fun w => b w * u w) = fun w => ∑ j ∈ Finset.range (n + 1), piece j w :=
    funext fun w => by simp only [piece, ← mul_assoc, repeatedPartialY_product_pointwise n b u sb su w.1 w.2]
  have hc : ContDiff ℝ ∞ (fun w => ∑ j ∈ Finset.range (n + 1), piece j w) :=
    hy ▸ repeatedPartialY_smooth n _ (sb.mul su)
  have cx : ContDiff ℝ ∞ (fun x : ℝ => (x,z.2)) := contDiff_id.prodMk contDiff_const
  change repeatedPartialX m (repeatedPartialY n (fun w => b w * u w)) (z.1,z.2) = _
  have hs (j : ℕ) (_ : j ∈ Finset.range (n + 1)) :
      ContDiffAt ℝ m (fun x => piece j (x,z.2)) z.1 := ((sy j).comp cx |>.of_le (by simp)).contDiffAt
  rw [hy, repeatedPartialX_eq_iteratedDeriv_slice m _ hc z.1 z.2, iteratedDeriv_fun_sum hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  change iteratedDeriv m (fun x => (n.choose j : ℝ) *
    (repeatedPartialY j b (x,z.2) * repeatedPartialY (n - j) u (x,z.2))) z.1 = _
  rw [iteratedDeriv_const_mul_field,
    ← repeatedPartialX_eq_iteratedDeriv_slice m _
      ((repeatedPartialY_smooth j b sb).mul (repeatedPartialY_smooth (n - j) u su)) z.1 z.2,
    repeatedPartialX_product_pointwise m _ _ (repeatedPartialY_smooth j b sb)
      (repeatedPartialY_smooth (n - j) u su), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [mixedPartial]; ring

/-- The two coordinate derivatives commute on a smooth field. -/
theorem smooth_partialX_partialY_commute (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) :
    partialX (partialY f) = partialY (partialX f) := by
  funext z
  have cd : ContDiff ℝ ∞ (fderiv ℝ f) := sf.fderiv_right (by simp)
  have differential (v : ℝ × ℝ) : fderiv ℝ (fun w => fderiv ℝ f w v) z =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z ((cd.differentiable (by simp) z).hasFDerivAt)).fderiv
  have symmetric : IsSymmSndFDerivAt ℝ f z := sf.contDiffAt.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun w => fderiv ℝ f w (0,1)) z (1,0) =
    fderiv ℝ (fun w => fderiv ℝ f w (1,0)) z (0,1)
  rw [differential, differential]
  exact symmetric.eq (1,0) (0,1)

/-- A fibre average has only price derivatives, which commute with integration. -/
theorem mixedPartial_marginal (L : ℝ) (m n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    mixedPartial (m,n) (liftX (marginal L f)) =
      if n = 0 then liftX (marginal L (repeatedPartialX m f)) else 0 := by
  cases n with
  | zero =>
    simp only [mixedPartial, repeatedPartialY, ite_true]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [repeatedPartialX, ih, repeatedPartialX]
      funext z
      exact (smooth_slice_derivative_x _ ((smooth_marginal L _ (repeatedPartialX_smooth m f hf)).comp
        contDiff_fst) z.1 z.2).unique (marginal_derivative L _ (repeatedPartialX_smooth m f hf) z.1)
  | succ n =>
    have sa : ContDiff ℝ ∞ (liftX (marginal L f)) := (smooth_marginal L _ hf).comp contDiff_fst
    have e : repeatedPartialY (n + 1) (liftX (marginal L f)) = 0 := by
      funext z
      rw [repeatedPartialY_eq_iteratedDeriv_slice _ _ sa z.1 z.2]
      simp only [liftX, iteratedDeriv_const, Nat.succ_ne_zero, ite_false, Pi.zero_apply]
    have z (m : ℕ) : repeatedPartialX m (0 : ℝ × ℝ → ℝ) = 0 := by
      funext z
      change repeatedPartialX m (fun _ : ℝ × ℝ => (0 : ℝ)) (z.1,z.2) = 0
      rw [repeatedPartialX_eq_iteratedDeriv_slice m _ contDiff_const z.1 z.2]
      simp only [iteratedDeriv_const, ite_self]
    simp only [Nat.succ_ne_zero, ite_false, mixedPartial, e, z]

end LSV
