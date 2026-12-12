import LSV.FiniteH4Penalty
import LSV.SpatialSmoothCutoffApproximation
import DufetelleMath.MathematicalFinance.TangentSpatialCurrents
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set LSV
open scoped ContDiff BigOperators

namespace DufetelleMath.MathematicalFinance

/-- All mixed spatial derivatives preserve zero price marginal. Derivatives
in the factor variable integrate to zero by periodicity, while derivatives
in price differentiate the already zero marginal. -/
theorem tangent_mixedPartial_zero_marginal (Lx Ly : ℝ) (hLy : 0 ≤ Ly)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u Lx Ly)
    (hu : marginal Ly u = 0) (β : ℕ × ℕ) :
    marginal Ly (mixedPartial β u) = 0 := by
  have pY (n : ℕ) : PeriodicXY (repeatedPartialY n u) Lx Ly := by
    induction n with
    | zero => exact pu
    | succ n ih => exact periodicXY_partialY _ Lx Ly (repeatedPartialY_smooth n u su) ih
  have hY (n : ℕ) : marginal Ly (repeatedPartialY n u) = 0 := by
    cases n with
    | zero => exact hu
    | succ n => exact marginal_partialY_zero Ly hLy _ ((repeatedPartialY_smooth n u su).of_le (by simp)) (pY n).2
  rcases β with ⟨i,j⟩
  let v := repeatedPartialY j u
  have sv : ContDiff ℝ ∞ v := repeatedPartialY_smooth j u su
  change marginal Ly (repeatedPartialX i v) = 0
  induction i with
  | zero => exact hY j
  | succ i ih =>
    exact tangent_zero_marginal_partialX Ly _ ((repeatedPartialX_smooth i v sv).of_le (by simp)) ih

/-- A separated kernel in the actual marginal representation of the
principal and crossed tangent currents. -/
noncomputable def tangentFibreOperator (L : ℝ) (a b u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  a z * marginal L (fun w => b w * u w) z.1

/-- In price, the commutator differentiates the two coefficient factors
and keeps the input undifferentiated. -/
theorem tangent_fibre_commutator_x (L : ℝ) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) :
    partialX (tangentFibreOperator L a b u) - tangentFibreOperator L a b (partialX u) =
      tangentFibreOperator L (partialX a) b u + tangentFibreOperator L a (partialX b) u := by
  let H := fun z : ℝ × ℝ => b z * u z
  have sH : ContDiff ℝ ∞ H := sb.mul su
  funext z
  rcases z with ⟨x,y⟩
  have hd := (smooth_slice_derivative_x a sa x y).mul (marginal_derivative L H sH x)
  have he := (smooth_slice_derivative_x _ (sa.mul ((smooth_marginal L H sH).comp contDiff_fst)) x y).unique hd
  change partialX (tangentFibreOperator L a b u) (x,y) = _ at he
  simp only [Pi.sub_apply, Pi.add_apply, he, tangentFibreOperator]
  have hsum : marginal L (partialX H) x =
      marginal L (fun z => partialX b z * u z) x + marginal L (fun z => b z * partialX u z) x := by
    have cx : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
    have i₁ : IntegrableOn (fun y => partialX b (x,y) * u (x,y)) (Icc 0 L) volume :=
      (((smooth_partialX b sb).continuous.mul su.continuous).comp cx).integrableOn_Icc
    have i₂ : IntegrableOn (fun y => b (x,y) * partialX u (x,y)) (Icc 0 L) volume :=
      ((sb.continuous.mul (smooth_partialX u su).continuous).comp cx).integrableOn_Icc
    unfold marginal
    rw [show partialX H = (fun z => partialX b z * u z + b z * partialX u z)
      from partialX_smooth_mul b u sb su, integral_add i₁ i₂]
  rw [hsum]
  ring

/-- In the factor coordinate, periodic integration by parts transfers
the input derivative to the inner coefficient of the kernel. -/
theorem tangent_fibre_commutator_y (Lx Ly : ℝ) (hLy : 0 ≤ Ly) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u)
    (pb : PeriodicXY b Lx Ly) (pu : PeriodicXY u Lx Ly) :
    partialY (tangentFibreOperator Ly a b u) - tangentFibreOperator Ly a b (partialY u) =
      tangentFibreOperator Ly (partialY a) b u + tangentFibreOperator Ly a (partialY b) u := by
  let H := fun z : ℝ × ℝ => b z * u z
  have sH : ContDiff ℝ ∞ H := sb.mul su
  funext z
  rcases z with ⟨x,y⟩
  have hY : marginal Ly (partialY H) = 0 :=
    marginal_partialY_zero Ly hLy H (sH.of_le (by simp)) (pb.mul pu).2
  have hsum : marginal Ly (fun z => partialY b z * u z) x +
      marginal Ly (fun z => b z * partialY u z) x = 0 := by
    have cx : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
    have i₁ : IntegrableOn (fun y => partialY b (x,y) * u (x,y)) (Icc 0 Ly) volume :=
      (((smooth_partialY b sb).continuous.mul su.continuous).comp cx).integrableOn_Icc
    have i₂ : IntegrableOn (fun y => b (x,y) * partialY u (x,y)) (Icc 0 Ly) volume :=
      ((sb.continuous.mul (smooth_partialY u su).continuous).comp cx).integrableOn_Icc
    have hh := congrFun hY x
    change (∫ y in Icc 0 Ly, partialY H (x,y)) = (0 : ℝ) at hh
    rwa [show partialY H = (fun z => partialY b z * u z + b z * partialY u z)
      from partialY_smooth_mul b u sb su, integral_add i₁ i₂] at hh
  have hd := (smooth_slice_derivative_y a sa x y).mul_const (marginal Ly H x)
  have he := (smooth_slice_derivative_y _ (sa.mul ((smooth_marginal Ly H sH).comp contDiff_fst)) x y).unique hd
  change partialY (tangentFibreOperator Ly a b u) (x,y) = _ at he
  simp only [Pi.sub_apply, Pi.add_apply, he, tangentFibreOperator]
  linear_combination -a (x,y) * hsum

private theorem partialY_tangentFibreOperator (L : ℝ) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) :
    partialY (tangentFibreOperator L a b u) = tangentFibreOperator L (partialY a) b u := by
  let H := fun z : ℝ × ℝ => b z * u z
  have sH : ContDiff ℝ ∞ H := sb.mul su
  funext z
  rcases z with ⟨x, y⟩
  exact (smooth_slice_derivative_y _ (sa.mul ((smooth_marginal L H sH).comp contDiff_fst)) x y).unique
    ((smooth_slice_derivative_y a sa x y).mul_const (marginal L H x))

/-- Factor differentiation of the output differentiates only the outer
coefficient of the separated fibre operator, at every spatial order. -/
theorem repeatedPartialY_tangentFibreOperator (L : ℝ) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (n : ℕ) :
    repeatedPartialY n (tangentFibreOperator L a b u) = tangentFibreOperator L (repeatedPartialY n a) b u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repeatedPartialY, ih]
    exact partialY_tangentFibreOperator L (repeatedPartialY n a) b u (repeatedPartialY_smooth n a sa) sb su

/-- Inside a separated fibre operator, repeated factor derivatives transfer
entirely to the inner coefficient by periodic integration by parts. -/
theorem tangentFibreOperator_repeatedPartialY (Lx Ly : ℝ) (hLy : 0 ≤ Ly) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u)
    (pb : PeriodicXY b Lx Ly) (pu : PeriodicXY u Lx Ly) (n : ℕ) :
    tangentFibreOperator Ly a b (repeatedPartialY n u) =
      (-1 : ℝ)^n • tangentFibreOperator Ly a (repeatedPartialY n b) u := by
  have pY (n : ℕ) : PeriodicXY (repeatedPartialY n u) Lx Ly := by
    induction n with
    | zero => exact pu
    | succ n ih => exact periodicXY_partialY _ Lx Ly (repeatedPartialY_smooth n u su) ih
  have commute (n : ℕ) (f : ℝ × ℝ → ℝ) :
      repeatedPartialY n (partialY f) = partialY (repeatedPartialY n f) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [repeatedPartialY, ih]
  induction n generalizing b with
  | zero => simp only [repeatedPartialY, pow_zero, one_smul]
  | succ n ih =>
    have sY := repeatedPartialY_smooth n u su
    have comm := tangent_fibre_commutator_y Lx Ly hLy a b (repeatedPartialY n u) sa sb sY pb (pY n)
    rw [partialY_tangentFibreOperator Ly a b (repeatedPartialY n u) sa sb sY] at comm
    have shift : tangentFibreOperator Ly a b (repeatedPartialY (n + 1) u) =
        -tangentFibreOperator Ly a (partialY b) (repeatedPartialY n u) := by
      funext z
      have h := congrFun comm z
      simp only [Pi.sub_apply, Pi.add_apply] at h
      change tangentFibreOperator Ly a b (partialY (repeatedPartialY n u)) z = _
      simp only [Pi.neg_apply]
      linarith only [h]
    rw [shift, ih (partialY b) (smooth_partialY b sb) (periodicXY_partialY _ _ _ sb pb), commute]
    funext z
    simp only [repeatedPartialY, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

private theorem repeatedPartialX_eq_iteratedDeriv_slice (n : ℕ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (x y : ℝ) :
    repeatedPartialX n u (x,y) = iteratedDeriv n (fun x => u (x,y)) x := by
  induction n generalizing x with
  | zero => simp [repeatedPartialX]
  | succ n ih =>
    have e : (fun x => repeatedPartialX n u (x,y)) = iteratedDeriv n (fun x => u (x,y)) := funext ih
    rw [iteratedDeriv_succ, ← e]
    exact (smooth_slice_derivative_x _ (repeatedPartialX_smooth n u su) x y).deriv.symm

private theorem iteratedDeriv_marginal_eq (n : ℕ) (L : ℝ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) : iteratedDeriv n (marginal L u) = marginal L (repeatedPartialX n u) := by
  induction n with
  | zero => simp [repeatedPartialX]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (marginal_derivative L _ (repeatedPartialX_smooth n u su) x).deriv

/-- The order-`n` price derivative distributes over the outer coefficient
and the price marginal of the inner coefficient times the input. -/
theorem repeatedPartialX_tangentFibreOperator (L : ℝ) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (n : ℕ) (z : ℝ × ℝ) :
    repeatedPartialX n (tangentFibreOperator L a b u) z =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * repeatedPartialX j a z *
        marginal L (repeatedPartialX (n - j) (fun w => b w * u w)) z.1 := by
  rcases z with ⟨x,y⟩
  let H := fun z : ℝ × ℝ => b z * u z
  have sH : ContDiff ℝ ∞ H := sb.mul su
  have cm : ContDiff ℝ ∞ (marginal L H) := smooth_marginal L H sH
  have ca : ContDiff ℝ ∞ (fun x => a (x,y)) := sa.comp (contDiff_id.prodMk contDiff_const)
  have cs : ContDiff ℝ ∞ (tangentFibreOperator L a b u) := sa.mul (cm.comp contDiff_fst)
  rw [repeatedPartialX_eq_iteratedDeriv_slice n _ cs x y]
  change iteratedDeriv n ((fun x => a (x,y)) * marginal L H) x = _
  rw [iteratedDeriv_mul (ca.of_le (by simp)).contDiffAt (cm.of_le (by simp)).contDiffAt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← repeatedPartialX_eq_iteratedDeriv_slice j a sa x y, iteratedDeriv_marginal_eq (n - j) L H sH]

end DufetelleMath.MathematicalFinance
