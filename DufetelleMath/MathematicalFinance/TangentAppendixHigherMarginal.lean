/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedGraphBound

/-! The closed scalar price equation and reconstruction of the Appendix A
inverse estimate from the marginal and zero-marginal parts. -/

open Filter LSV MeasureTheory Set

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s
private abbrev H (s : ℕ) := periodicSobolevHn 1 1 s
private abbrev μ (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private abbrev Y (T : ℝ) (s : ℕ) := Lp (H s) 2 (μ T)

/-- The sum of the strong spatial, intermediate trace, and weak time
derivative norms in Appendix A. -/
def periodicHigherGraphSumNorm {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : X T s) : ℝ :=
  ‖u.val.1‖ + ‖periodicHigherContinuousTrace hT s u‖ + ‖u.val.2‖

theorem norm_le_periodicHigherGraphSumNorm {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : X T s) :
    ‖u‖ ≤ periodicHigherGraphSumNorm hT s u := by
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ ‖u.val.1‖ + ‖periodicHigherContinuousTrace hT s u‖ + ‖u.val.2‖
  let Tr : C(↥(Icc 0 T), H (s + 1)) := periodicHigherContinuousTrace hT s u
  have hn : 0 ≤ ‖Tr‖ :=
    (norm_nonneg _).trans (ContinuousMap.norm_coe_le_norm Tr ⟨0, left_mem_Icc.mpr hT⟩)
  have h₁ : 0 ≤ ‖u.val.1‖ := norm_nonneg _
  have h₂ : 0 ≤ ‖u.val.2‖ := norm_nonneg _
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ ‖u.val.1‖ + ‖Tr‖ + ‖u.val.2‖
  exact max_le (by linarith only [hn,h₂]) (by linarith only [hn,h₁])

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem periodicHigherGraphSumNorm_add_le {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u v : X T s) :
    periodicHigherGraphSumNorm hT s (u + v) ≤
      periodicHigherGraphSumNorm hT s u + periodicHigherGraphSumNorm hT s v := by
  let tr : X T s →L[ℝ] C(↥(Icc 0 T), H (s + 1)) := periodicHigherContinuousTrace hT s
  have et : ‖tr (u + v)‖ = ‖tr u + tr v‖ :=
    congrArg (fun z : C(↥(Icc 0 T), H (s + 1)) => ‖z‖) (tr.map_add u v)
  have ht : ‖tr (u + v)‖ ≤ ‖tr u‖ + ‖tr v‖ := et.trans_le (norm_add_le (tr u) (tr v))
  have h₁ : ‖(u + v).val.1‖ ≤ ‖u.val.1‖ + ‖v.val.1‖ := norm_add_le u.val.1 v.val.1
  have h₂ : ‖(u + v).val.2‖ ≤ ‖u.val.2‖ + ‖v.val.2‖ := norm_add_le u.val.2 v.val.2
  change _ + ‖tr (u + v)‖ + _ ≤ (_ + ‖tr u‖ + _) + (_ + ‖tr v‖ + _)
  linarith only [ht,h₁,h₂]

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The value of the time graph projection equals the lifted price
marginal almost everywhere. -/
theorem periodicHigherEnergyFibreProjection_value_ae (T : ℝ) (s : ℕ) (u : X T s) :
    ((periodicHigherEnergyFibreProjection T s u).val.1 : ℝ → H (s+2)) =ᵐ[μ T]
      fun t => periodicHigherFibreProjection (s+2) (u.val.1 t) := by
  let P := periodicHigherFibreProjection (s+2)
  change ⇑(P.compLpL 2 (μ T) u.val.1) =ᵐ[μ T] fun t => P (u.val.1 t)
  exact P.coeFn_compLpL u.val.1

set_option maxHeartbeats 1700000 in
/-- Subtracting the lifted marginal gives a state in the closed
zero-marginal time graph. -/
theorem periodicHigherEnergyFibreProjection_sub_zero_ae (T : ℝ) (s : ℕ) (u : X T s) :
    ∀ᵐ t ∂μ T, periodicHigherFibreProjection (s+2)
      ((u - periodicHigherEnergyFibreProjection T s u).val.1 t) = 0 := by
  let l := periodicHigherEnergyFibreProjection T s u
  change ∀ᵐ t ∂μ T, periodicHigherFibreProjection (s+2) ((u.val.1 - l.val.1) t) = 0
  filter_upwards [Lp.coeFn_sub u.val.1 l.val.1,
    periodicHigherEnergyFibreProjection_value_ae T s u] with t hs hp
  change (u.val.1 - l.val.1) t = u.val.1 t - l.val.1 t at hs
  rw [hs, hp, map_sub, periodicHigherFibreProjection_idempotent, sub_self]

set_option maxHeartbeats 1800000 in
/-- A square-integrable source has a lifted price marginal of no larger
Bochner norm. -/
theorem norm_periodicHigherSourceFibreProjection_le (T : ℝ) (s : ℕ) (f : Y T s) :
    ‖(periodicHigherFibreProjection s).compLpL 2 (μ T) f‖ ≤ ‖f‖ := by
  refine ((periodicHigherFibreProjection s).norm_compLp_le f).trans ?_
  exact (mul_le_mul_of_nonneg_right (norm_periodicHigherFibreProjection_le_one s)
    (norm_nonneg f)).trans_eq (one_mul _)

set_option maxHeartbeats 3100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar lifted price estimate and the zero-marginal estimate
assemble into the Appendix A bound on the full graph. -/
theorem tangentAppendixClosedGraph_strong_bound_of_marginal {T Bₐ Bᵤ K : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (L : X T s →L[ℝ] Y T s) (hL : ‖L‖ ≤ K) (hBₐ : 0 ≤ Bₐ) (hBᵤ : 0 ≤ Bᵤ)
    (hscalar : ∀ u, periodicHigherGraphSumNorm hT s (periodicHigherEnergyFibreProjection T s u) ≤
      Bₐ * ‖(periodicHigherFibreProjection s).compLpL 2 (μ T) (L u)‖)
    (hzero : ∀ u : X T s, (∀ᵐ t ∂μ T, periodicHigherFibreProjection (s+2) (u.val.1 t) = 0) →
      periodicHigherGraphSumNorm hT s u ≤ Bᵤ * ‖L u‖)
    (r : X T s) :
    periodicHigherGraphSumNorm hT s r ≤ (Bₐ + Bᵤ * (1 + K * Bₐ)) * ‖L r‖ := by
  let l := periodicHigherEnergyFibreProjection T s r
  let u := r - l
  let N := periodicHigherGraphSumNorm hT s
  have hK : 0 ≤ K := (norm_nonneg L).trans hL
  have hl : N l ≤ Bₐ * ‖L r‖ :=
    (hscalar r).trans (mul_le_mul_of_nonneg_left (norm_periodicHigherSourceFibreProjection_le T s (L r)) hBₐ)
  have hn : ‖l‖ ≤ Bₐ * ‖L r‖ := (norm_le_periodicHigherGraphSumNorm hT s l).trans hl
  have hnorm_l : ‖L l‖ ≤ K * (Bₐ * ‖L r‖) :=
    (L.le_opNorm l).trans (mul_le_mul hL hn (norm_nonneg l) hK)
  have hf : ‖L u‖ ≤ (1 + K * Bₐ) * ‖L r‖ := calc
    ‖L u‖ = ‖L r - L l‖ := congrArg (fun y : Y T s => ‖y‖) (L.map_sub r l)
    _ ≤ ‖L r‖ + ‖L l‖ := norm_sub_le (L r) (L l)
    _ ≤ ‖L r‖ + K * (Bₐ * ‖L r‖) := add_le_add le_rfl hnorm_l
    _ = _ := by ring
  have hu : N u ≤ Bᵤ * ((1 + K * Bₐ) * ‖L r‖) :=
    (hzero u (periodicHigherEnergyFibreProjection_sub_zero_ae T s r)).trans
      (mul_le_mul_of_nonneg_left hf hBᵤ)
  have split : l + u = r := by
    change l + (r - l) = r
    exact (add_comm l (r - l)).trans (sub_add_cancel r l)
  calc
    N r = N (l + u) := congrArg N split.symm
    _ ≤ N l + N u := periodicHigherGraphSumNorm_add_le hT s l u
    _ ≤ _ := (add_le_add hl hu).trans_eq (by ring)

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reconstruction estimate applies to the actual solution obtained
from the bounded inverse. -/
theorem tangentAppendixClosedGraph_inverse_sum_bound_of_marginal {T Bₐ Bᵤ K : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (L : X T s →L[ℝ] Y T s) (hInv : L.IsInvertible)
    (hL : ‖L‖ ≤ K) (hBₐ : 0 ≤ Bₐ) (hBᵤ : 0 ≤ Bᵤ)
    (hscalar : ∀ u, periodicHigherGraphSumNorm hT s (periodicHigherEnergyFibreProjection T s u) ≤
      Bₐ * ‖(periodicHigherFibreProjection s).compLpL 2 (μ T) (L u)‖)
    (hzero : ∀ u : X T s, (∀ᵐ t ∂μ T, periodicHigherFibreProjection (s+2) (u.val.1 t) = 0) →
      periodicHigherGraphSumNorm hT s u ≤ Bᵤ * ‖L u‖)
    (f : Y T s) :
    periodicHigherGraphSumNorm hT s (L.inverse f) ≤ (Bₐ + Bᵤ * (1 + K * Bₐ)) * ‖f‖ := by
  obtain ⟨r, hr⟩ := hInv.surjective f
  have ir : L.inverse f = r := (congrArg (fun g : Y T s => L.inverse g) hr.symm).trans
    (hInv.inverse_apply_self r)
  calc
    _ = periodicHigherGraphSumNorm hT s r := congrArg (periodicHigherGraphSumNorm hT s) ir
    _ ≤ (Bₐ + Bᵤ * (1 + K * Bₐ)) * ‖L r‖ :=
      tangentAppendixClosedGraph_strong_bound_of_marginal hT s L hL hBₐ hBᵤ hscalar hzero r
    _ = _ := congrArg (fun g : Y T s => (Bₐ + Bᵤ * (1 + K * Bₐ)) * ‖g‖) hr


private abbrev Smooth := smoothPeriodicFunctions 1 1

/-- The prescribed local variance lifted to the unit price-factor torus. -/
def tangentScalarPriceVariance (d : TorusLSVData) (hx : d.Lx = 1) : Smooth :=
  ⟨liftX d.a, d.sa.comp contDiff_fst, periodic_liftX d.a 1 1 (hx ▸ d.per_a)⟩

/-- The higher scalar price current `((a ℓ)ₓ + a ℓ)/2`. -/
def tangentHigherScalarPriceCurrent (s : ℕ) (d : TorusLSVData) (hx : d.Lx = 1) :
    H (s + 1) →L[ℝ] H s :=
  (1 / 2 : ℝ) • ((periodicSobolevHnDx 1 1 s + periodicSobolevHnRestrict 1 1 (Nat.le_succ s)).comp
    (periodicUnitSobolevMultiplier (s + 1) (tangentScalarPriceVariance d hx)))

/-- The negative price divergence of the scalar marginal current. -/
def tangentHigherScalarPriceSpatialOperator (s : ℕ) (d : TorusLSVData) (hx : d.Lx = 1) :
    H (s + 2) →L[ℝ] H s :=
  -(periodicSobolevHnDx 1 1 s).comp (tangentHigherScalarPriceCurrent (s + 1) d hx)

private def scalarPriceCurrentField (d : TorusLSVData) (hx : d.Lx = 1) (u : Smooth) : Smooth :=
  let v : Smooth := ⟨fun z => d.a z.1 * u.val z, (d.sa.comp contDiff_fst).mul u.prop.1,
    (tangentScalarPriceVariance d hx).prop.2.mul u.prop.2⟩
  let vx : Smooth := ⟨partialX v.val, smooth_partialX _ v.prop.1, periodicXY_partialX _ _ _ v.prop.1 v.prop.2⟩
  (1 / 2 : ℝ) • (vx + v)

private theorem tangentHigherScalarPriceCurrent_on_smooth (s : ℕ) (d : TorusLSVData) (hx : d.Lx = 1)
    (u : Smooth) :
    tangentHigherScalarPriceCurrent s d hx (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) u) =
      smoothPeriodicHigherSobolevLinearMap 1 1 s (scalarPriceCurrentField d hx u) := by
  let a := tangentScalarPriceVariance d hx
  let v : Smooth := ⟨fun z => a.val z * u.val z, a.prop.1.mul u.prop.1, a.prop.2.mul u.prop.2⟩
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 s
  change (1 / 2 : ℝ) • ((periodicSobolevHnDx 1 1 s + periodicSobolevHnRestrict 1 1 (Nat.le_succ s))
    (periodicUnitSobolevMultiplier (s + 1) a (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) u))) = _
  rw [periodicUnitSobolevMultiplier_on_smooth]
  change (1 / 2 : ℝ) • (periodicSobolevHnDx 1 1 s (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) v) +
    periodicSobolevHnRestrict 1 1 (Nat.le_succ s) (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) v)) = _
  rw [periodicSobolevHnDx_on_smooth, periodicSobolevHnRestrict_on_smooth]
  let vx : Smooth := ⟨partialX v.val, smooth_partialX _ v.prop.1, periodicXY_partialX _ _ _ v.prop.1 v.prop.2⟩
  change (1 / 2 : ℝ) • (j vx + j v) = j ((1 / 2 : ℝ) • (vx + v))
  rw [map_smul, map_add]

private theorem scalarPriceCurrentField_fibreAverage (d : TorusLSVData) (hx : d.Lx = 1)
    (hy : d.Ly = 1) (u x : Smooth) (h : x.val = tangentPriceCurrent d u.val) :
    periodicSmoothFibreAverage x = scalarPriceCurrentField d hx (periodicSmoothFibreAverage u) := by
  have hp : PeriodicXY u.val d.Lx d.Ly := by rw [hx,hy]; exact u.prop.2
  have hm := tangentPriceCurrent_marginal d u.val u.prop.1 hp
  dsimp only at hm
  rw [hy] at hm
  apply Subtype.ext
  funext z
  change marginal 1 x.val z.1 = (1 / 2 : ℝ) *
    (partialX (liftX fun t => d.a t * marginal 1 u.val t) z + d.a z.1 * marginal 1 u.val z.1)
  rw [h,hm]
  change (deriv (fun t => d.a t * marginal 1 u.val t) z.1 + d.a z.1 * marginal 1 u.val z.1) / 2 = _
  have hxD : partialX (liftX fun t => d.a t * marginal 1 u.val t) z =
      deriv (fun t => d.a t * marginal 1 u.val t) z.1 := by
    exact (smooth_slice_derivative_x _ ((d.sa.mul (smooth_marginal 1 _ u.prop.1)).comp contDiff_fst)
      z.1 z.2).deriv.symm
  rw [hxD]
  ring

set_option maxHeartbeats 2300000 in
/-- The price current of the closed tangent operator projects to the
scalar price current of the lifted marginal. -/
theorem tangentHigherPhysicalCurrents_project_price (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (u : H (s + 2)) :
    periodicHigherFibreProjection (s + 1)
      (tangentHigherCurrentsFromMultipliers s (tangentHigherPhysicalMultipliers (s + 2) d hx hy) u).1 =
      tangentHigherScalarPriceCurrent (s + 1) d hx (periodicHigherFibreProjection (s + 2) u) := by
  let Q := periodicHigherFibreProjection (s + 1)
  let P := periodicHigherFibreProjection (s + 2)
  let Curr := tangentHigherCurrentsFromMultipliers s (tangentHigherPhysicalMultipliers (s + 2) d hx hy)
  let J := tangentHigherScalarPriceCurrent (s + 1) d hx
  have heq : (fun v => Q (Curr v).1) = fun v => J (P v) := by
    apply (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)).equalizer
      (Q.continuous.comp Curr.continuous.fst) (J.continuous.comp P.continuous)
    funext v
    obtain ⟨x,y,hxv,_,e⟩ := tangentHigherCurrentsFromMultipliers_physical_on_smooth s d hx hy
      (tangentHigherPhysicalMultipliers (s + 2) d hx hy)
      (fun i w => periodicUnitSobolevMultiplier_on_smooth _ _ _) v
    change Q (Curr (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) v)).1 =
      J (P (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) v))
    rw [show Curr _ = _ from e]
    dsimp only [Q, P, J]
    rw [periodicHigherFibreProjection_on_smooth, periodicHigherFibreProjection_on_smooth,
      tangentHigherScalarPriceCurrent_on_smooth, scalarPriceCurrentField_fibreAverage d hx hy v x hxv]
  exact congrFun heq u

set_option maxHeartbeats 2200000 in
/-- Projecting the strong physical spatial equation gives exactly the
scalar price generator on the lifted marginal. -/
theorem tangentHigherPhysicalSpatialOperator_project (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (u : H (s + 2)) :
    periodicHigherFibreProjection s (tangentHigherPhysicalSpatialOperator s d hx hy u) =
      tangentHigherScalarPriceSpatialOperator s d hx (periodicHigherFibreProjection (s + 2) u) := by
  let Z := tangentHigherCurrentsFromMultipliers s (tangentHigherPhysicalMultipliers (s + 2) d hx hy) u
  let Q := periodicHigherFibreProjection s
  let R := periodicHigherFibreProjection (s + 1)
  let Dx := periodicSobolevHnDx 1 1 s
  let Dy := periodicSobolevHnDy 1 1 s
  have hX : Q (Dx Z.1) = Dx (R Z.1) :=
    DFunLike.congr_fun (periodicHigherFibreProjection_commutes_dx s).symm Z.1
  have hY : Q (Dy Z.2) = 0 := DFunLike.congr_fun (periodicHigherFibreProjection_comp_dy_eq_zero s) Z.2
  change Q (-(Dx Z.1 + Dy Z.2)) =
    -(Dx (tangentHigherScalarPriceCurrent (s + 1) d hx (periodicHigherFibreProjection (s + 2) u)))
  rw [map_neg, map_add, hX, hY, add_zero, show R Z.1 = _ from tangentHigherPhysicalCurrents_project_price s d hx hy u]

/-- The spatial realization evaluates to the derivative of the scalar
price flux on every smooth state. -/
theorem tangentHigherScalarPriceCurrent_smooth_flux (s : ℕ) (d : TorusLSVData) (hx : d.Lx = 1)
    (u : Smooth) :
    ∃ v : Smooth,
      v.val = (fun z => (partialX (fun w => d.a w.1 * u.val w) z + d.a z.1 * u.val z) / 2) ∧
      tangentHigherScalarPriceCurrent s d hx (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v := by
  refine ⟨scalarPriceCurrentField d hx u, ?_, tangentHigherScalarPriceCurrent_on_smooth s d hx u⟩
  funext z
  change (1 / 2 : ℝ) * (partialX (fun w => d.a w.1 * u.val w) z + d.a z.1 * u.val z) = _
  ring


set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected physical time equation is the lifted scalar price
equation with the projected source and zero initial trace. -/
theorem tangentHigherPhysicalParabolicOperator_project_ae {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ q, (d q).Lx = 1) (hy : ∀ q, (d q).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (p : P) (u : X T s) :
    let l := periodicHigherEnergyFibreProjection T s u
    let L := tangentHigherPhysicalParabolicOperator hT s d hx hy hd p
    let f := (periodicHigherFibreProjection s).compLpL 2 (μ T) (L u)
    ∀ᵐ t ∂μ T,
      let q := (p, Analysis.clampTimeInterval hT t)
      f t = tangentHigherScalarPriceSpatialOperator s (d q) (hx q) (l.val.1 t) + l.val.2 t := by
  intro l L f
  let R := periodicHigherFibreProjection s
  let Q := periodicHigherFibreProjection (s + 2)
  have he : ∀ᵐ t ∂μ T, l.val.1 t = Q (u.val.1 t) :=
    periodicHigherEnergyFibreProjection_value_ae T s u
  have hdTime : ∀ᵐ t ∂μ T, l.val.2 t = R (u.val.2 t) := by
    change ⇑(R.compLpL 2 (μ T) u.val.2) =ᵐ[μ T] fun t => R (u.val.2 t)
    exact R.coeFn_compLpL u.val.2
  have hF : ∀ᵐ t ∂μ T, f t = R (L u t) := R.coeFn_compLpL (L u)
  have hL : ∀ᵐ t ∂μ T,
      L u t = tangentHigherPhysicalTimePath hT s d hx hy hd p t (u.val.1 t) + u.val.2 t :=
    tangentHigherPhysicalParabolicOperator_coe hT s d hx hy hd p u
  filter_upwards [he, hdTime, hF, hL] with t hl hlt hf hsource
  let q := (p, Analysis.clampTimeInterval hT t)
  have hLu : L u t = tangentHigherPhysicalSpatialOperator s (d q) (hx q) (hy q) (u.val.1 t) + u.val.2 t := by
    simpa only [tangentHigherPhysicalTimePath_apply] using hsource
  change f t = tangentHigherScalarPriceSpatialOperator s (d q) (hx q) (l.val.1 t) + l.val.2 t
  calc
    f t = R (L u t) := hf
    _ = R (tangentHigherPhysicalSpatialOperator s (d q) (hx q) (hy q) (u.val.1 t) + u.val.2 t) :=
      congrArg (fun v : H s => R v) hLu
    _ = R (tangentHigherPhysicalSpatialOperator s (d q) (hx q) (hy q) (u.val.1 t)) + R (u.val.2 t) :=
      R.map_add _ _
    _ = tangentHigherScalarPriceSpatialOperator s (d q) (hx q) (l.val.1 t) + l.val.2 t := by
      rw [← hlt, hl]
      exact congrArg (fun v : H s => v + l.val.2 t)
        (tangentHigherPhysicalSpatialOperator_project s (d q) (hx q) (hy q) (u.val.1 t))

end

end DufetelleMath.MathematicalFinance
