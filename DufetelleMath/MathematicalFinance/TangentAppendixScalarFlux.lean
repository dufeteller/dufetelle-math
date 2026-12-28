/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixHigherMarginal
import DufetelleMath.MathematicalFinance.TangentMarginalWeakForm
import DufetelleMath.MathematicalFinance.TangentPhysicalFluxRemainders

/-! Coercivity and the mixed Leibniz bounds for the closed scalar price current. -/

open Filter LSV LSV.CommonMarginal MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev X := PeriodicRectangleL2 1 1
private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)
private noncomputable abbrev ν := rectangleMeasure 1 1
private abbrev Cell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The principal scalar price test sums the pairings of `a/2` times
each horizontal derivative jet with the same jet. -/
noncomputable def tangentAppendixClosedScalarPrincipalTest (d : TorusLSVData) (k : ℕ)
    (u : H (k+1)) : ℝ :=
  ∑ α : PeriodicDerivativeIndex k,
    let g := (periodicSobolevHnDx 1 1 k u).val α
    ⟪Analysis.lpBoundedMultiplier (tangentScalarPriceCoefficients d).1 g, g⟫_ℝ

/-- On the lifted price graph the vertical derivative is zero. The
principal scalar test controls the full quadratic gradient with
coefficient `a₀/2`. -/
theorem tangentAppendixClosedScalarPrincipal_coercivity (d : TorusLSVData) (k : ℕ)
    (u : H (k+1)) (hfixed : periodicHigherFibreProjection (k+1) u = u)
    (a₀ : ℝ) (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x) :
    a₀ / 2 * tangentAppendixClosedGradientNorm k u ^ 2 ≤
      tangentAppendixClosedScalarPrincipalTest d k u := by
  let c := (tangentScalarPriceCoefficients d).1
  let Dx := periodicSobolevHnDx 1 1 k
  let Dy := periodicSobolevHnDy 1 1 k
  have hy : Dy u = 0 := by
    have e : Dy (periodicHigherFibreProjection (k+1) u) = 0 :=
      DFunLike.congr_fun (periodicHigherFibreProjection_dy_eq_zero k) u
    rwa [hfixed] at e
  have support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [show μ = rectangleMeasure 1 1 by simp [μ, cellMeasure, rectangleMeasure]]
    exact rectangleMeasure_ae_mem 1 1
  have ha' : ∀ᵐ z ∂μ, a₀ / 2 ≤ c z := by
    filter_upwards [support] with z hz
    rw [show c z = d.a z.1 / 2 from (tangentScalarPriceCoefficients_apply d z hz.1).1]
    exact div_le_div_of_nonneg_right (ha z.1 hz.1) (by norm_num)
  have he : tangentAppendixClosedGradientNorm k u ^ 2 =
      ∑ α : PeriodicDerivativeIndex k, ‖(Dx u).val α‖ ^ 2 := by
    unfold tangentAppendixClosedGradientNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun α _ => ?_
    have ez : (Dy u).val α = 0 := congrArg (fun v : H k => v.val α) hy
    change ‖(Dx u).val α‖^2 + ‖(Dy u).val α‖^2 = _
    rw [ez, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  unfold tangentAppendixClosedScalarPrincipalTest
  rw [he, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  let g := (Dx u).val α
  let J := Analysis.lpBoundedMultiplier c g
  have iG := (Lp.memLp g).integrable_sq
  change a₀ / 2 * ‖g‖^2 ≤ ⟪J, g⟫_ℝ
  have eg : ‖g‖^2 = ∫ z, (g z)^2 ∂μ := by
    simpa only [Lp.toLp_coeFn] using LSV.real_L2_norm_sq (Lp.memLp g)
  rw [L2.inner_def, eg, ← integral_const_mul]
  apply integral_mono_ae (iG.const_mul _) (L2.integrable_inner J g)
  filter_upwards [ha', Analysis.lpBoundedMultiplier_coe c g] with z hz hx
  change a₀ / 2 * (g z)^2 ≤ ⟪J z,g z⟫_ℝ
  rw [Real.inner_apply, show J z = c z * g z from hx]
  calc
    _ ≤ c z * (g z)^2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    _ = _ := by ring

/-- The non-principal scalar current is bounded by the coefficient-only
Leibniz budget times the order-`k` Sobolev norm. The principal coefficients
multiply the horizontal derivative and the drift multiplies the value. -/
theorem lpNorm_tangentScalarPriceRemainder_le_sobolev (k m n : ℕ) (h : m+n ≤ k)
    (u : smoothPeriodicFunctions 1 1) (a b : ℝ × ℝ → ℝ)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (A B : ℕ → ℕ → ℝ)
    (ha : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ Cell, |mixedPartial (i,j) a z| ≤ A i j)
    (hb : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ Cell, |mixedPartial (i,j) b z| ≤ B i j) :
    lpNorm (mixedPartial (m,n) (a * partialX u.val + b * u.val) -
      a * partialX (mixedPartial (m,n) u.val)) 2 ν ≤
      (mixedFluxLeibnizRemainder m n A (fun _ _ => 1) +
        (mixedFluxLeibnizRemainder m n B (fun _ _ => 1) + B 0 0)) *
      ‖smoothPeriodicHigherSobolevLinearMap 1 1 k u‖ := by
  let v := partialX u.val
  let N := ‖smoothPeriodicHigherSobolevLinearMap 1 1 k u‖
  let U (i j : ℕ) := lpNorm (mixedPartial (i,j) u.val) 2 ν
  let V (i j : ℕ) := lpNorm (mixedPartial (i,j) v) 2 ν
  let D := mixedPartial (m,n) (a*v) - a * mixedPartial (m,n) v
  have sv : ContDiff ℝ ∞ v := smooth_partialX _ u.prop.1
  have sD : ContDiff ℝ ∞ D :=
    (mixedPartial_smooth _ _ (sa.mul sv)).sub (sa.mul (mixedPartial_smooth _ _ sv))
  have e : mixedPartial (m,n) (a * partialX u.val + b * u.val) -
      a * partialX (mixedPartial (m,n) u.val) = D + mixedPartial (m,n) (b*u.val) := by
    change mixedPartial (m,n) (a*v + b*u.val) - a * partialX (mixedPartial (m,n) u.val) = _
    have hadd := mixedPartial_add_fields (a*v) (b*u.val) (sa.mul sv) (sb.mul u.prop.1) m n
    rw [hadd, ← mixedPartial_partialX _ u.prop.1]
    dsimp only [v,D]
    abel
  have nz (M : ℕ → ℕ → ℝ) (c : ℝ × ℝ → ℝ)
      (hc : ∀ i ≤ m, ∀ j ≤ n, ∀ z ∈ Cell, |mixedPartial (i,j) c z| ≤ M i j) :
      ∀ i ≤ m, ∀ j ≤ n, 0 ≤ M i j :=
    fun i hi j hj => (abs_nonneg _).trans (hc i hi j hj (0,0)
      ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩)
  have bu (i j : ℕ) (hij : i+j ≤ k) : U i j ≤ N :=
    lpNorm_mixedPartial_le_smoothPeriodicHigherSobolev_norm k u i j hij
  have bv (i j : ℕ) (hij : i+j < m+n) : V i j ≤ N := by
    change lpNorm (mixedPartial (i,j) (partialX u.val)) 2 ν ≤ N
    rw [show mixedPartial (i,j) (partialX u.val) = mixedPartial (i+1,j) u.val from
      mixedPartial_partialX _ u.prop.1 i j]
    exact bu (i+1) j (by omega)
  have hP : lpNorm D 2 ν ≤ mixedFluxLeibnizRemainder m n A (fun _ _ => 1) * N :=
    (lpNorm_mixedPartial_mul_commutator_le a v sa sv m n A ha).trans
      (mixedFluxLeibnizRemainder_le_mul m n A V N (nz A a ha) (fun i _ j _ hij => bv i j hij))
  have hR : lpNorm (mixedPartial (m,n) (b*u.val)) 2 ν ≤
      (mixedFluxLeibnizRemainder m n B (fun _ _ => 1) + B 0 0) * N := by
    have h₀ := nz B b hb
    refine (lpNorm_mixedPartial_mul_le b u.val sb u.prop.1 m n B hb).trans ?_
    rw [add_mul]
    exact add_le_add (mixedFluxLeibnizRemainder_le_mul m n B U N h₀ (fun i _ j _ hij => bu i j (by omega)))
      (mul_le_mul_of_nonneg_left (bu m n h) (h₀ 0 (Nat.zero_le m) 0 (Nat.zero_le n)))
  rw [e, add_mul]
  exact (lpNorm_add_le (rectangle_continuous_memLp_two 1 1 _ sD.continuous) (by norm_num)).trans
    (add_le_add hP hR)

/-- Smooth principal and drift coefficients of the scalar price current. -/
noncomputable def tangentScalarPriceSmoothCoefficients (d : TorusLSVData) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun z => d.a z.1 / 2, fun z => (deriv d.a z.1 + d.a z.1) / 2)

private theorem tangentScalarPriceSmoothCoefficients_smooth (d : TorusLSVData) :
    ContDiff ℝ ∞ (tangentScalarPriceSmoothCoefficients d).1 ∧
      ContDiff ℝ ∞ (tangentScalarPriceSmoothCoefficients d).2 := by
  have hd : ContDiff ℝ ∞ (deriv d.a) := ContDiff.deriv' (by simpa using d.sa)
  exact ⟨(d.sa.comp contDiff_fst).div_const 2, ((hd.add d.sa).comp contDiff_fst).div_const 2⟩

/-- The coefficient-only Leibniz budget for the scalar price flux remainders. -/
noncomputable def tangentScalarPriceRemainderBudget (k : ℕ) (A B : ℕ → ℕ → ℝ) : ℝ :=
  ∑ α : PeriodicDerivativeIndex k,
    let m := α.val.1.val
    let n := α.val.2.val
    mixedFluxLeibnizRemainder m n A (fun _ _ => 1) +
      (mixedFluxLeibnizRemainder m n B (fun _ _ => 1) + B 0 0)

/-- Test the closed higher scalar current against the horizontal
derivative of each closed state jet. -/
noncomputable def tangentAppendixClosedScalarFluxTest (d : TorusLSVData) (hx : d.Lx = 1)
    (k : ℕ) (u : H (k+1)) : ℝ :=
  ∑ α : PeriodicDerivativeIndex k,
    ⟪(tangentHigherScalarPriceCurrent k d hx u).val α, (periodicSobolevHnDx 1 1 k u).val α⟫_ℝ

private noncomputable def tangentScalarPriceRemainderCoordinate (d : TorusLSVData) (hx : d.Lx = 1)
    (k : ℕ) (α : PeriodicDerivativeIndex k) (u : H (k+1)) : X :=
  (tangentHigherScalarPriceCurrent k d hx u).val α -
    Analysis.lpBoundedMultiplier (tangentScalarPriceCoefficients d).1 ((periodicSobolevHnDx 1 1 k u).val α)

private theorem tangentAppendixClosedScalarFluxTest_sub_principal (d : TorusLSVData)
    (hx : d.Lx = 1) (k : ℕ) (u : H (k+1)) :
    tangentAppendixClosedScalarFluxTest d hx k u - tangentAppendixClosedScalarPrincipalTest d k u =
      ∑ α : PeriodicDerivativeIndex k,
        ⟪tangentScalarPriceRemainderCoordinate d hx k α u, (periodicSobolevHnDx 1 1 k u).val α⟫_ℝ := by
  unfold tangentAppendixClosedScalarFluxTest tangentAppendixClosedScalarPrincipalTest
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ => (inner_sub_left _ _ _).symm

private theorem current_on_smooth_coordinates (d : TorusLSVData) (hx : d.Lx = 1)
    (k : ℕ) (u : smoothPeriodicFunctions 1 1) (α : PeriodicDerivativeIndex k) :
    let a := (tangentScalarPriceSmoothCoefficients d).1
    let b := (tangentScalarPriceSmoothCoefficients d).2
    let m := α.val.1.val
    let n := α.val.2.val
    (tangentScalarPriceRemainderCoordinate d hx k α (smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u) :
      ℝ × ℝ → ℝ)  =ᵐ[μ]
      mixedPartial (m,n) (a * partialX u.val + b * u.val) -
        a * partialX (mixedPartial (m,n) u.val) := by
  intro a b m n
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 k
  let f := smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) u
  let ux : smoothPeriodicFunctions 1 1 :=
    ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ _ _ u.prop.1 u.prop.2⟩
  let c := (tangentScalarPriceCoefficients d).1
  obtain ⟨v,hv,hvC⟩ := tangentHigherScalarPriceCurrent_smooth_flux k d hx u
  have hc : v.val = a * partialX u.val + b * u.val := by
    funext z
    have sa : ContDiff ℝ ∞ (fun w : ℝ × ℝ => d.a w.1) := d.sa.comp contDiff_fst
    have hp := congrFun (partialX_smooth_mul (fun w : ℝ × ℝ => d.a w.1) u.val sa u.prop.1) z
    have hdx : partialX (fun w : ℝ × ℝ => d.a w.1) z = deriv d.a z.1 :=
      (smooth_slice_derivative_x _ sa z.1 z.2).deriv.symm
    rw [hv]
    change (partialX (fun w => d.a w.1 * u.val w) z + d.a z.1 * u.val z) / 2 = _
    rw [hp, hdx]
    change _ = (d.a z.1 / 2) * partialX u.val z + ((deriv d.a z.1 + d.a z.1) / 2) * u.val z
    ring
  have hν : ν = μ := by simp [ν, μ, cellMeasure, rectangleMeasure]
  have support : ∀ᵐ z ∂μ, z ∈ Cell := by rw [← hν]; exact rectangleMeasure_ae_mem 1 1
  have ha : (c : ℝ × ℝ → ℝ) =ᵐ[μ] a := by
    filter_upwards [support] with z hz
    exact (tangentScalarPriceCoefficients_apply d z hz.1).1
  have eDx : periodicSobolevHnDx 1 1 k f = j ux := periodicSobolevHnDx_on_smooth 1 1 k u
  change ⇑((tangentHigherScalarPriceCurrent k d hx f).val α -
    Analysis.lpBoundedMultiplier c ((periodicSobolevHnDx 1 1 k f).val α))  =ᵐ[μ] _
  rw [show tangentHigherScalarPriceCurrent k d hx f = j v from hvC, eDx, ← hc]
  filter_upwards [Lp.coeFn_sub ((j v).val α) (Analysis.lpBoundedMultiplier c ((j ux).val α)),
    smoothPeriodicHigherSobolevJet_coe 1 1 k v α, smoothPeriodicHigherSobolevJet_coe 1 1 k ux α,
    Analysis.lpBoundedMultiplier_coe c ((j ux).val α), ha] with z hs hj hg hp hca
  change _ = mixedPartial (m,n) v.val z - a z * partialX (mixedPartial (m,n) u.val) z
  change _ = ((j v).val α) z - (Analysis.lpBoundedMultiplier c ((j ux).val α)) z at hs
  change ((j v).val α) z = mixedPartial (m,n) v.val z at hj
  change ((j ux).val α) z = mixedPartial (m,n) (partialX u.val) z at hg
  rw [hs, hj, hp, hg, hca]
  exact congrArg (fun w : ℝ × ℝ → ℝ => mixedPartial (m,n) v.val z - a z * w z)
    (mixedPartial_partialX _ u.prop.1 m n)

set_option maxHeartbeats 2400000 in
/-- The closed scalar flux test differs from its principal term by at
most the scalar coefficient remainder budget times the state and
gradient norms. -/
theorem abs_tangentAppendixClosedScalarFluxTest_sub_principal_le (d : TorusLSVData)
    (hx : d.Lx = 1) (k : ℕ) (A B : ℕ → ℕ → ℝ)
    (ha : ∀ i j, i+j ≤ k → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients d).1 z| ≤ A i j)
    (hb : ∀ i j, i+j ≤ k → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients d).2 z| ≤ B i j)
    (u : H (k+1)) :
    let N := tangentAppendixClosedStateNorm k (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u)
    let D := tangentAppendixClosedGradientNorm k u
    |tangentAppendixClosedScalarFluxTest d hx k u - tangentAppendixClosedScalarPrincipalTest d k u| ≤
      tangentScalarPriceRemainderBudget k A B * N * D := by
  intro N D
  let C := tangentScalarPriceRemainderBudget k A B
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  let Dx := periodicSobolevHnDx 1 1 k
  let E := tangentScalarPriceRemainderCoordinate d hx k
  let S (v : H (k+1)) := ∑ α : PeriodicDerivativeIndex k, ⟪E α v,(Dx v).val α⟫_ℝ
  have cCoord (a : PeriodicDerivativeIndex k) : Continuous (fun v : H k => v.val a) :=
    (continuous_apply a).comp continuous_subtype_val
  have cE (a : PeriodicDerivativeIndex k) : Continuous (E a) :=
    ((cCoord a).comp (tangentHigherScalarPriceCurrent k d hx).continuous).sub
      ((Analysis.lpBoundedMultiplier (tangentScalarPriceCoefficients d).1 : X →L[ℝ] X).continuous.comp
        ((cCoord a).comp Dx.continuous))
  have cS : Continuous S := continuous_finsetSum _ fun a _ => (cE a).inner ((cCoord a).comp Dx.continuous)
  have cN : Continuous (fun v : H (k+1) => tangentAppendixClosedStateNorm k (R v)) :=
    (continuous_tangentAppendixClosedStateNorm k).comp R.continuous
  have cl : IsClosed {v | |S v| ≤ C * tangentAppendixClosedStateNorm k (R v) * tangentAppendixClosedGradientNorm k v} :=
    isClosed_le (continuous_abs.comp cS) ((continuous_const.mul cN).mul (continuous_tangentAppendixClosedGradientNorm k))
  rw [tangentAppendixClosedScalarFluxTest_sub_principal]
  change |S u| ≤ C * tangentAppendixClosedStateNorm k (R u) * tangentAppendixClosedGradientNorm k u
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (k+1)).induction_on u cl fun w => ?_
  let U := smoothPeriodicHigherSobolevLinearMap 1 1 (k+1) w
  let N := tangentAppendixClosedStateNorm k (R U)
  let D := tangentAppendixClosedGradientNorm k U
  have hN : ‖smoothPeriodicHigherSobolevLinearMap 1 1 k w‖ ≤ N := by
    change ‖smoothPeriodicHigherSobolevLinearMap 1 1 k w‖ ≤ tangentAppendixClosedStateNorm k (R U)
    rw [show R U = _ from periodicSobolevHnRestrict_on_smooth 1 1 (Nat.le_succ k) w,
      tangentAppendixClosedStateNorm_on_smooth]
    exact norm_smoothPeriodicHigherSobolevLinearMap_le_tangentAppendixStateNorm k w
  have hD (α : PeriodicDerivativeIndex k) : ‖(Dx U).val α‖ ≤ D := by
    apply Real.le_sqrt_of_sq_le
    exact (le_add_of_nonneg_right (sq_nonneg ‖(periodicSobolevHnDy 1 1 k U).val α‖)).trans
      (Finset.single_le_sum (f := fun β => ‖(Dx U).val β‖^2 + ‖(periodicSobolevHnDy 1 1 k U).val β‖^2)
        (fun β _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ α))
  let Cα (α : PeriodicDerivativeIndex k) :=
    mixedFluxLeibnizRemainder α.val.1.val α.val.2.val A (fun _ _ => 1) +
      (mixedFluxLeibnizRemainder α.val.1.val α.val.2.val B (fun _ _ => 1) + B 0 0)
  have hα (α : PeriodicDerivativeIndex k) :
      ‖E α U‖ ≤ Cα α * ‖smoothPeriodicHigherSobolevLinearMap 1 1 k w‖ := by
    have hnorm := norm_periodicRectangleL2_eq_lpNorm_of_ae (current_on_smooth_coordinates d hx k w α)
    rw [show ‖E α U‖ = _ from hnorm]
    exact lpNorm_tangentScalarPriceRemainder_le_sobolev k _ _ α.prop w _ _
      (tangentScalarPriceSmoothCoefficients_smooth d).1 (tangentScalarPriceSmoothCoefficients_smooth d).2 A B
      (fun i hi j hj z hz => ha i j (by have := α.prop; omega) z hz)
      (fun i hi j hj z hz => hb i j (by have := α.prop; omega) z hz)
  have hn : ∀ i j, i+j ≤ k → 0 ≤ A i j ∧ 0 ≤ B i j := fun i j hij =>
    ⟨(abs_nonneg _).trans (ha i j hij (0,0) ⟨left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr zero_le_one⟩),
    (abs_nonneg _).trans (hb i j hij (0,0) ⟨left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr zero_le_one⟩)⟩
  have hCα (α : PeriodicDerivativeIndex k) : 0 ≤ Cα α := by
    rcases α with ⟨⟨m,n⟩, hmn⟩
    change m.val + n.val ≤ k at hmn
    have hbudget (F : ℕ → ℕ → ℝ) (hF : ∀ i j, i+j ≤ k → 0 ≤ F i j) :
        0 ≤ mixedFluxLeibnizRemainder m.val n.val F (fun _ _ => 1) := by
      unfold mixedFluxLeibnizRemainder
      refine add_nonneg (Finset.sum_nonneg fun i hi => ?_) (Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun i hi => ?_)
      · exact mul_nonneg (by positivity) (mul_nonneg (hF _ _ (by have := Finset.mem_range.mp hi; omega)) zero_le_one)
      · exact mul_nonneg (by positivity) (mul_nonneg (hF _ _ (by
          have := Finset.mem_range.mp hi
          have := Finset.mem_range.mp hj
          omega)) zero_le_one)
    exact add_nonneg (hbudget A (fun i j h => (hn i j h).1))
      (add_nonneg (hbudget B (fun i j h => (hn i j h).2)) (hn 0 0 (by omega)).2)
  have hα' (α : PeriodicDerivativeIndex k) : ‖E α U‖ ≤ Cα α * N :=
    (hα α).trans (mul_le_mul_of_nonneg_left hN (hCα α))
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have bound : |S U| ≤ (∑ α, Cα α) * N * D := calc
    _ ≤ ∑ α : PeriodicDerivativeIndex k, |⟪E α U, (Dx U).val α⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α : PeriodicDerivativeIndex k, Cα α * N * D := by
      exact Finset.sum_le_sum fun α _ => (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hD α) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hα' α) hD0))
    _ = _ := by simp only [Finset.sum_mul]
  exact bound

end DufetelleMath.MathematicalFinance
