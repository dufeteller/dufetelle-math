import LSV.FiniteH4Penalty
import LSV.SpatialSmoothCutoffApproximation
import DufetelleMath.MathematicalFinance.TangentSpatialCurrents
import DufetelleMath.MathematicalFinance.TangentSpatialNorms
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

/-- The separated fibre operator on the unit torus is bounded in L² by
the product of the supremum bounds of its two coefficients. -/
theorem lpNorm_tangentFibreOperator_le (a b u : ℝ × ℝ → ℝ) (A B : ℝ)
    (ca : Continuous a) (cb : Continuous b) (cu : Continuous u)
    (ha : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |a z| ≤ A)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |b z| ≤ B) :
    lpNorm (tangentFibreOperator 1 a b u) 2 (rectangleMeasure 1 1) ≤
      A * B * lpNorm u 2 (rectangleMeasure 1 1) := by
  let F := tangentFibreOperator 1 a b u
  let U (x : ℝ) := ∫ y in (0 : ℝ)..1, (u (x,y))^2
  let K := A^2 * B^2
  have atZero : (0,0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  have Apos : 0 ≤ A := (abs_nonneg _).trans (ha _ atZero)
  have Bpos : 0 ≤ B := (abs_nonneg _).trans (hb _ atZero)
  have intc (V : ℝ × ℝ → ℝ) (cV : Continuous V) : Continuous (fun x => marginal 1 V x) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => V (x,y)) cV isCompact_Icc
  have intc' (V : ℝ × ℝ → ℝ) (cV : Continuous V) : Continuous (fun x => ∫ y in (0 : ℝ)..1, V (x,y)) := by
    simpa only [marginal, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using intc V cV
  have cF : Continuous F := ca.mul ((intc _ (cb.mul cu)).comp continuous_fst)
  have cU : Continuous U := intc' _ (cu.pow 2)
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (mul_nonneg Apos Bpos) lpNorm_nonneg)).mp
  rw [mul_pow, mul_pow, lpNorm_two_sq_eq F (rectangle_continuous_memLp_two 1 1 F cF),
    lpNorm_two_sq_eq u (rectangle_continuous_memLp_two 1 1 u cu),
    ← tangent_unit_fibreIntegral_eq (fun z => (F z)^2) (cF.pow 2),
    ← tangent_unit_fibreIntegral_eq (fun z => (u z)^2) (cu.pow 2)]
  change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (F (x,y))^2) ≤ K * ∫ x in (0 : ℝ)..1, U x
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((intc' _ (cF.pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul cU).intervalIntegrable _ _) ?_
  intro x hx
  have slice : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  calc
    _ ≤ ∫ y in (0 : ℝ)..1, K * U x := by
      refine intervalIntegral.integral_mono_on zero_le_one (((cF.pow 2).comp slice).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      intro y hy
      change (a (x,y) * marginal 1 (fun z => b z * u z) x)^2 ≤ _
      simp only [marginal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact Analysis.fibreKernel_sq_le (a := fun x y => a (x,y)) (b := fun x y => b (x,y))
        (u := fun x y => u (x,y)) (cb.comp slice) (cu.comp slice) (ha _ ⟨hx,hy⟩) (fun y hy => hb _ ⟨hx,hy⟩)
    _ = _ := by simp

/-- The factor commutator of any order has an order-zero L² bound. All
factor derivatives may be transferred to the two coefficient fields. -/
theorem lpNorm_tangentFibreOperator_factorCommutator_le (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u)
    (pb : PeriodicXY b 1 1) (pu : PeriodicXY u 1 1)
    (n : ℕ) (A B An Bn : ℝ)
    (ha : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |a z| ≤ A)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |b z| ≤ B)
    (ha' : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |repeatedPartialY n a z| ≤ An)
    (hb' : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |repeatedPartialY n b z| ≤ Bn) :
    lpNorm (repeatedPartialY n (tangentFibreOperator 1 a b u) -
      tangentFibreOperator 1 a b (repeatedPartialY n u)) 2 (rectangleMeasure 1 1) ≤
        (An * B + A * Bn) * lpNorm u 2 (rectangleMeasure 1 1) := by
  rw [repeatedPartialY_tangentFibreOperator 1 a b u sa sb su n,
    tangentFibreOperator_repeatedPartialY 1 1 zero_le_one a b u sa sb su pb pu n]
  let ν := rectangleMeasure 1 1
  let F := tangentFibreOperator 1 (repeatedPartialY n a) b u
  let G := tangentFibreOperator 1 a (repeatedPartialY n b) u
  let sign := (-1 : ℝ)^n
  have contM : Continuous (fun x => marginal 1 (fun z => b z * u z) x) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => b (x,y) * u (x,y))
      (sb.continuous.mul su.continuous) isCompact_Icc
  have cF : Continuous F := (repeatedPartialY_smooth n a sa).continuous.mul (contM.comp continuous_fst)
  have normF : lpNorm F 2 ν ≤ An * B * lpNorm u 2 ν :=
    lpNorm_tangentFibreOperator_le _ b u An B (repeatedPartialY_smooth n a sa).continuous sb.continuous su.continuous ha' hb
  have normG : lpNorm G 2 ν ≤ A * Bn * lpNorm u 2 ν :=
    lpNorm_tangentFibreOperator_le a _ u A Bn sa.continuous (repeatedPartialY_smooth n b sb).continuous su.continuous ha hb'
  have normSign : ‖sign‖ = 1 := by simp [sign, norm_pow]
  change lpNorm (F - sign • G) 2 ν ≤ _
  calc
    _ ≤ lpNorm F 2 ν + lpNorm (sign • G) 2 ν :=
      lpNorm_sub_le (rectangle_continuous_memLp_two 1 1 F cF) (by norm_num)
    _ = lpNorm F 2 ν + lpNorm G 2 ν := by
      rw [lpNorm_const_smul]
      change lpNorm F 2 ν + ‖sign‖ * lpNorm G 2 ν = _
      rw [normSign, one_mul]
    _ ≤ An * B * lpNorm u 2 ν + A * Bn * lpNorm u 2 ν := add_le_add normF normG
    _ = _ := (add_mul _ _ _).symm

private theorem repeatedPartialX_product_pointwise (n : ℕ) (b u : ℝ × ℝ → ℝ)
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

/-- The full price-direction Leibniz expansion consists of separated
kernels. The input derivative has order `n-j-k` in each summand. -/
theorem repeatedPartialX_tangentFibreOperator_expansion (L : ℝ) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (n : ℕ) (z : ℝ × ℝ) :
    repeatedPartialX n (tangentFibreOperator L a b u) z =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1),
        (n.choose j : ℝ) * ((n - j).choose k : ℝ) *
          tangentFibreOperator L (repeatedPartialX j a) (repeatedPartialX k b)
            (repeatedPartialX (n - j - k) u) z := by
  rw [repeatedPartialX_tangentFibreOperator L a b u sa sb su n z]
  refine Finset.sum_congr rfl fun j _ => ?_
  let r := n - j
  let f (k : ℕ) (y : ℝ) := (r.choose k : ℝ) * repeatedPartialX k b (z.1,y) *
    repeatedPartialX (r - k) u (z.1,y)
  have integralEq : marginal L (repeatedPartialX r (fun w => b w * u w)) z.1 =
      ∑ k ∈ Finset.range (r + 1), ∫ y in Icc 0 L, f k y := by
    change (∫ y in Icc 0 L, repeatedPartialX r (fun w => b w * u w) (z.1,y)) = _
    simp_rw [repeatedPartialX_product_pointwise r b u sb su]
    change (∫ y in Icc 0 L, ∑ k ∈ Finset.range (r + 1), f k y) = _
    apply integral_finsetSum
    intro k _
    have cp : Continuous (fun y : ℝ => (z.1,y)) := continuous_const.prodMk continuous_id
    exact ((continuous_const.mul ((repeatedPartialX_smooth k b sb).continuous.comp cp)).mul
      ((repeatedPartialX_smooth (r - k) u su).continuous.comp cp)).integrableOn_Icc
  change (n.choose j : ℝ) * repeatedPartialX j a z * marginal L (repeatedPartialX r (fun w => b w * u w)) z.1 = _
  rw [integralEq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (n.choose j : ℝ) * repeatedPartialX j a z * (∫ y in Icc 0 L, f k y) = _
  simp only [f, mul_assoc (r.choose k : ℝ), integral_const_mul, tangentFibreOperator, marginal, r]
  ring

/-- The order-`n` price commutator contains only terms in which at least
one derivative falls on a coefficient. -/
theorem repeatedPartialX_tangentFibreOperator_commutator (L : ℝ) (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u) (n : ℕ) (z : ℝ × ℝ) :
    let term (j k : ℕ) := (n.choose j : ℝ) * ((n - j).choose k : ℝ) *
      tangentFibreOperator L (repeatedPartialX j a) (repeatedPartialX k b)
        (repeatedPartialX (n - j - k) u) z
    repeatedPartialX n (tangentFibreOperator L a b u) z -
      tangentFibreOperator L a b (repeatedPartialX n u) z =
      (∑ k ∈ Finset.range n, term 0 (k + 1)) +
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - (j + 1) + 1), term (j + 1) k := by
  intro term
  have expansion : repeatedPartialX n (tangentFibreOperator L a b u) z =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1), term j k :=
    repeatedPartialX_tangentFibreOperator_expansion L a b u sa sb su n z
  have base : term 0 0 = tangentFibreOperator L a b (repeatedPartialX n u) z := by
    simp [term, repeatedPartialX]
  rw [expansion, ← base, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [Finset.sum_range_succ' (f := term 0)]
  ring

/-- The order-`n` price commutator is bounded by the coefficient suprema
and spatial derivative norms of the input of order strictly below `n`. -/
theorem lpNorm_tangentFibreOperator_priceCommutator_le (a b u : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (su : ContDiff ℝ ∞ u)
    (n : ℕ) (A B : ℕ → ℝ)
    (ha : ∀ j ≤ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |repeatedPartialX j a z| ≤ A j)
    (hb : ∀ k ≤ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |repeatedPartialX k b z| ≤ B k) :
    let μ := rectangleMeasure 1 1
    let bound (j k : ℕ) := (n.choose j : ℝ) * ((n - j).choose k : ℝ) *
      (A j * B k * lpNorm (repeatedPartialX (n - j - k) u) 2 μ)
    lpNorm (repeatedPartialX n (tangentFibreOperator 1 a b u) -
      tangentFibreOperator 1 a b (repeatedPartialX n u)) 2 μ ≤
      (∑ k ∈ Finset.range n, bound 0 (k + 1)) +
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - (j + 1) + 1), bound (j + 1) k := by
  intro μ bound
  let K (j k : ℕ) := tangentFibreOperator 1 (repeatedPartialX j a) (repeatedPartialX k b)
    (repeatedPartialX (n - j - k) u)
  let c (j k : ℕ) := (n.choose j : ℝ) * ((n - j).choose k : ℝ)
  let f (j k : ℕ) := c j k • K j k
  have meas (j k : ℕ) : MemLp (f j k) 2 μ := by
    have cb := (repeatedPartialX_smooth k b sb).continuous
    have cu := (repeatedPartialX_smooth (n - j - k) u su).continuous
    have cavg : Continuous (fun x => marginal 1 (fun z => repeatedPartialX k b z *
        repeatedPartialX (n - j - k) u z) x) :=
      continuous_parametric_integral_of_continuous (μ := volume) (cb.mul cu) isCompact_Icc
    have cK : Continuous (K j k) :=
      (repeatedPartialX_smooth j a sa).continuous.mul (cavg.comp continuous_fst)
    exact (rectangle_continuous_memLp_two 1 1 _ cK).const_smul _
  have term_bound (j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) : lpNorm (f j k) 2 μ ≤ bound j k := by
    have h : lpNorm (K j k) 2 μ ≤ A j * B k * lpNorm (repeatedPartialX (n - j - k) u) 2 μ :=
      lpNorm_tangentFibreOperator_le _ _ _ (A j) (B k)
        (repeatedPartialX_smooth j a sa).continuous (repeatedPartialX_smooth k b sb).continuous
        (repeatedPartialX_smooth (n - j - k) u su).continuous (ha j hj) (hb k hk)
    have hc : 0 ≤ c j k := by dsimp only [c]; positivity
    rw [show f j k = c j k • K j k from rfl, lpNorm_const_smul]
    change ‖c j k‖ * lpNorm (K j k) 2 μ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h hc
  let L := ∑ k ∈ Finset.range n, f 0 (k + 1)
  let R (j : ℕ) := ∑ k ∈ Finset.range (n - (j + 1) + 1), f (j + 1) k
  have eq : repeatedPartialX n (tangentFibreOperator 1 a b u) -
      tangentFibreOperator 1 a b (repeatedPartialX n u) = L + ∑ j ∈ Finset.range n, R j := by
    funext z
    simp only [L, R, f, K, c, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact repeatedPartialX_tangentFibreOperator_commutator 1 a b u sa sb su n z
  have mL : MemLp L 2 μ := memLp_finsetSum' _ (fun k _ => meas 0 (k + 1))
  have mR (j : ℕ) : MemLp (R j) 2 μ := memLp_finsetSum' _ (fun k _ => meas (j + 1) k)
  have lbound : lpNorm L 2 μ ≤ ∑ k ∈ Finset.range n, bound 0 (k + 1) :=
    (lpNorm_sum_le (fun k _ => meas 0 (k + 1)) (by norm_num)).trans
      (Finset.sum_le_sum (fun k hk => term_bound 0 (k + 1) (Nat.zero_le n)
        (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
  have rbound (j : ℕ) (hj : j ∈ Finset.range n) :
      lpNorm (R j) 2 μ ≤ ∑ k ∈ Finset.range (n - (j + 1) + 1), bound (j + 1) k :=
    (lpNorm_sum_le (fun k _ => meas (j + 1) k) (by norm_num)).trans
      (Finset.sum_le_sum (fun k hk => term_bound (j + 1) k (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.sub_le _ _))))
  rw [eq]
  exact (lpNorm_add_le mL (by norm_num)).trans (add_le_add lbound
    ((lpNorm_sum_le (fun j _ => mR j) (by norm_num)).trans (Finset.sum_le_sum (fun j hj => rbound j hj))))

end DufetelleMath.MathematicalFinance
