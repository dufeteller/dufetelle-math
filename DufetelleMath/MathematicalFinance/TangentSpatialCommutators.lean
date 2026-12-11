import LSV.FiniteH4Penalty
import LSV.SpatialSmoothCutoffApproximation
import DufetelleMath.MathematicalFinance.TangentSpatialCurrents

open MeasureTheory Set LSV
open scoped ContDiff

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

end DufetelleMath.MathematicalFinance
