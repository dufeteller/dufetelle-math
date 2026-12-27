/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentFourierSobolev
import DufetelleMath.MathematicalFinance.PeriodicSmoothSobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace DufetelleMath.MathematicalFinance

private theorem cell_ibp_complex {L : ℝ} (hL : 0 ≤ L) (a da v dv : ℝ → ℂ)
    (ca : Continuous a) (cda : Continuous da) (cv : Continuous v) (cdv : Continuous dv)
    (ha : Function.Periodic a L) (hv : Function.Periodic v L)
    (hda : ∀ s, HasDerivAt a (da s) s) (hdv : ∀ s, HasDerivAt v (dv s) s) :
    (∫ s, a s * dv s ∂cellMeasure L) = -(∫ s, da s * v s ∂cellMeasure L) := by
  have ep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := L) ca.continuousOn cv.continuousOn (fun s _ => hda s) (fun s _ => hdv s)
    (cda.intervalIntegrable _ _) (cdv.intervalIntegrable _ _)
  have ea : a L = a 0 := by simpa only [zero_add] using ha 0
  have ev : v L = v 0 := by simpa only [zero_add] using hv 0
  rw [ea, ev, sub_self, zero_sub, intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at ep
  unfold cellMeasure
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure, ep, smul_neg]

/-- Integration by parts in a coordinate of the normalized periodic rectangle. -/
private theorem normalizedRectangle_ibp_complex {Lx Ly : ℝ} (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (a ax ay v vx vy : ℝ × ℝ → ℂ)
    (ca : Continuous a) (cax : Continuous ax) (cay : Continuous ay)
    (cv : Continuous v) (cvx : Continuous vx) (cvy : Continuous vy)
    (pax : ∀ y, Function.Periodic (fun x => a (x,y)) Lx)
    (pay : ∀ x, Function.Periodic (fun y => a (x,y)) Ly)
    (pvx : ∀ y, Function.Periodic (fun x => v (x,y)) Lx)
    (pvy : ∀ x, Function.Periodic (fun y => v (x,y)) Ly)
    (hax : ∀ x y, HasDerivAt (fun s => a (s,y)) (ax (x,y)) x)
    (hay : ∀ x y, HasDerivAt (fun s => a (x,s)) (ay (x,y)) y)
    (hvx : ∀ x y, HasDerivAt (fun s => v (s,y)) (vx (x,y)) x)
    (hvy : ∀ x y, HasDerivAt (fun s => v (x,s)) (vy (x,y)) y) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    (∫ z, a z * vx z ∂ν) = -(∫ z, ax z * v z ∂ν) ∧
      (∫ z, a z * vy z ∂ν) = -(∫ z, ay z * v z ∂ν) := by
  intro ν
  let _ : SFinite (cellMeasure Lx) := by unfold cellMeasure; infer_instance
  let _ : SFinite (cellMeasure Ly) := by unfold cellMeasure; infer_instance
  have ci (f : ℝ × ℝ → ℂ) (cf : Continuous f) : Integrable f ν := by
    change Integrable f ((cellMeasure Lx).prod (cellMeasure Ly))
    rw [normalized_rectangle_measure]
    apply Integrable.smul_measure _ (by finiteness)
    rw [rectangleMeasure, Measure.prod_restrict]
    exact cf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  constructor
  · change (∫ z, a z * vx z ∂(cellMeasure Lx).prod (cellMeasure Ly)) = _
    rw [integral_prod_symm _ (ci _ (ca.fun_mul cvx)),
      integral_prod_symm _ (ci _ (cax.fun_mul cv)), ← MeasureTheory.integral_neg]
    refine integral_congr_ae (ae_of_all _ (fun y => ?_))
    let side (x : ℝ) := (x,y)
    have cs : Continuous side := continuous_id.prodMk continuous_const
    exact cell_ibp_complex hx _ _ _ _ (ca.comp cs) (cax.comp cs) (cv.comp cs) (cvx.comp cs)
      (pax y) (pvx y) (fun x => hax x y) (fun x => hvx x y)
  · change (∫ z, a z * vy z ∂(cellMeasure Lx).prod (cellMeasure Ly)) = _
    rw [integral_prod _ (ci _ (ca.fun_mul cvy)),
      integral_prod _ (ci _ (cay.fun_mul cv)), ← MeasureTheory.integral_neg]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    let side (y : ℝ) := (x,y)
    have cs : Continuous side := continuous_const.prodMk continuous_id
    exact cell_ibp_complex hy _ _ _ _ (ca.comp cs) (cay.comp cs) (cv.comp cs) (cvy.comp cs)
      (pay x) (pvy x) (hay x) (hvy x)

private theorem smooth_real_fourier_coefficients {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (P : ℝ × ℝ → ℝ) (sP : ContDiff ℝ ∞ P) (pP : PeriodicXY P Lx Ly) (i : Fin 2 → ℤ) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let b := rectangleFourierBasis hx hy
    let C := Complex.ofRealCLM.compLpL 2 ν
    let c := ((2 * Real.pi * (i 0 : ℝ) / Lx : ℝ) : ℂ) * Complex.I
    let d := ((2 * Real.pi * (i 1 : ℝ) / Ly : ℝ) : ℂ) * Complex.I
    let v := smoothPeriodicSobolevJet Lx Ly P sP
    ⟪b i,C v.2.1⟫_ℂ = c * ⟪b i,C v.1⟫_ℂ ∧ ⟪b i,C v.2.2⟫_ℂ = d * ⟪b i,C v.1⟫_ℂ := by
  intro ν b C c d v
  let φ := character Lx Ly i
  let a (z : ℝ × ℝ) := conj (φ z)
  let Z (z : ℝ × ℝ) := (P z : ℂ)
  let X (z : ℝ × ℝ) := (partialX P z : ℂ)
  let Y (z : ℝ × ℝ) := (partialY P z : ℂ)
  obtain ⟨sφ,pφx,pφy⟩ := character_test hx hy i
  have ca : Continuous a := Complex.conjCLE.continuous.comp sφ.continuous
  have hc : conj c = -c := by dsimp only [c]; rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hd : conj d = -d := by dsimp only [d]; rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have dx (x y : ℝ) : HasDerivAt (fun s => a (s,y)) (-c * a (x,y)) x := by
    have H := ((sφ.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable (by simp) x).hasDerivAt
    change HasDerivAt _ (priceTestDerivative φ (x,y)) _ at H
    rw [(character_derivatives i (x,y)).1] at H
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x H
    change HasDerivAt (fun s => a (s,y)) (conj (c * φ (x,y))) x at h
    rwa [map_mul, hc] at h
  have dy (x y : ℝ) : HasDerivAt (fun s => a (x,s)) (-d * a (x,y)) y := by
    have H := ((sφ.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt
    change HasDerivAt _ (factorTestDerivative φ (x,y)) _ at H
    rw [(character_derivatives i (x,y)).2] at H
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y H
    change HasDerivAt (fun s => a (x,s)) (conj (d * φ (x,y))) y at h
    rwa [map_mul, hd] at h
  have cv : Continuous Z := Complex.continuous_ofReal.comp sP.continuous
  have cx : Continuous X := Complex.continuous_ofReal.comp (smooth_partialX P sP).continuous
  have cy : Continuous Y := Complex.continuous_ofReal.comp (smooth_partialY P sP).continuous
  have ibp := normalizedRectangle_ibp_complex hx.le hy.le a (fun z => -c * a z) (fun z => -d * a z)
    Z X Y ca (ca.const_mul _) (ca.const_mul _) cv cx cy
    (fun y => (pφx y).comp (fun z => conj z)) (fun x => (pφy x).comp (fun z => conj z))
    (fun y => (pP.1 y).comp Complex.ofReal) (fun x => (pP.2 x).comp Complex.ofReal) dx dy
    (fun x y => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (smooth_slice_derivative_x P sP x y))
    (fun x y => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (smooth_slice_derivative_y P sP x y))
  have representation (w : ℝ × ℝ → ℝ) (hw : MemLp w 2 ν) :
      ⟪b i,C (hw.toLp w)⟫_ℂ = ∫ z, a z * (w z : ℂ) ∂ν := by
    rw [rectangle_fourier_coefficient hx hy]
    apply integral_congr_ae
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (hw.toLp w), hw.coeFn_toLp] with z hC hwz
    change (C (hw.toLp w)) z = ((hw.toLp w) z : ℂ) at hC
    rw [hC,hwz]
    rfl
  have ew : ⟪b i,C v.1⟫_ℂ = ∫ z, a z * Z z ∂ν :=
    representation P (continuous_memLp_periodicRectangle Lx Ly sP.continuous)
  have ex : ⟪b i,C v.2.1⟫_ℂ = ∫ z, a z * X z ∂ν :=
    representation _ (continuous_memLp_periodicRectangle Lx Ly (smooth_partialX P sP).continuous)
  have ey : ⟪b i,C v.2.2⟫_ℂ = ∫ z, a z * Y z ∂ν :=
    representation _ (continuous_memLp_periodicRectangle Lx Ly (smooth_partialY P sP).continuous)
  have reduce (k : ℂ) (V : ℝ × ℝ → ℂ)
      (h : (∫ z, a z * V z ∂ν) = -(∫ z, (-k * a z) * Z z ∂ν)) :
      (∫ z, a z * V z ∂ν) = k * ∫ z, a z * Z z ∂ν := by
    simpa only [mul_assoc, neg_mul, integral_neg, neg_neg, integral_const_mul] using h
  rw [ew,ex,ey]
  exact ⟨reduce c X ibp.1, reduce d Y ibp.2⟩

/-- Complexifying a real periodic Sobolev test gives its two Fourier
multiplier identities. Both identities extend by closedness from smooth tests. -/
theorem periodicSobolevH1_fourier_tests {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (v : periodicSobolevH1 Lx Ly) (i : Fin 2 → ℤ) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let b := rectangleFourierBasis hx hy
    let C := Complex.ofRealCLM.compLpL 2 ν
    let c := ((2 * Real.pi * (i 0 : ℝ) / Lx : ℝ) : ℂ) * Complex.I
    let d := ((2 * Real.pi * (i 1 : ℝ) / Ly : ℝ) : ℂ) * Complex.I
    ⟪b i,C v.val.2.1⟫_ℂ = c * ⟪b i,C v.val.1⟫_ℂ ∧
      ⟪b i,C v.val.2.2⟫_ℂ = d * ⟪b i,C v.val.1⟫_ℂ := by
  intro ν b C c d
  let E := PeriodicRectangleL2 Lx Ly
  let M : E →L[ℝ] ℂ := ((innerSL ℂ (b i)).restrictScalars ℝ).comp C
  let p := ContinuousLinearMap.fst ℝ E (E × E)
  let q := ContinuousLinearMap.snd ℝ E (E × E)
  let L (w : E × E × E →L[ℝ] E) (k : ℂ) : E × E × E →L[ℝ] ℂ :=
    M.comp w - ((ContinuousLinearMap.mul ℂ ℂ k).restrictScalars ℝ).comp (M.comp p)
  let K := (L ((ContinuousLinearMap.fst ℝ E E).comp q) c).ker ⊓
    (L ((ContinuousLinearMap.snd ℝ E E).comp q) d).ker
  have hK : IsClosed (K : Set (E × E × E)) :=
    (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)
  have eK (w : E × E × E) : w ∈ K ↔
      ⟪b i,C w.2.1⟫_ℂ = c * ⟪b i,C w.1⟫_ℂ ∧ ⟪b i,C w.2.2⟫_ℂ = d * ⟪b i,C w.1⟫_ℂ := by
    change (⟪b i,C w.2.1⟫_ℂ - c * ⟪b i,C w.1⟫_ℂ = 0 ∧
      ⟪b i,C w.2.2⟫_ℂ - d * ⟪b i,C w.1⟫_ℂ = 0) ↔ _
    simp only [sub_eq_zero]
  have leK : periodicSobolevH1 Lx Ly ≤ K := by
    refine Submodule.topologicalClosure_minimal _ ?_ hK
    apply Submodule.span_le.mpr
    rintro w ⟨P,sP,pP,rfl⟩
    exact (eK _).mpr (smooth_real_fourier_coefficients hx hy P sP pP i)
  exact (eK _).mp (leK v.property)

/-- The derivative coordinates of any periodic integer-order Sobolev
field have the expected Fourier multipliers. -/
theorem periodicSobolevHn_fourier_tests {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (s : ℕ)
    (u : periodicSobolevHn Lx Ly s) (α : PeriodicDerivativeIndex s) (i : Fin 2 → ℤ) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let b := rectangleFourierBasis hx hy
    let C := Complex.ofRealCLM.compLpL 2 ν
    let α₀ : PeriodicDerivativeIndex s := ⟨(0,0), by simp⟩
    let a := rectangleDerivativeMultiplier Lx (i 0)
    let d := rectangleDerivativeMultiplier Ly (i 1)
    ⟪b i, C (u.val α)⟫_ℂ = a^(α.val.1 : ℕ) * (d^(α.val.2 : ℕ) * ⟪b i, C (u.val α₀)⟫_ℂ) := by
  intro ν b C α₀ a d
  let E := PeriodicRectangleL2 Lx Ly
  let V := periodicSobolevHn Lx Ly s
  let j := smoothPeriodicHigherSobolevLinearMap Lx Ly s
  let M : E →L[ℝ] ℂ := ((innerSL ℂ (b i)).restrictScalars ℝ).comp C
  let J (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :=
    (continuous_memLp_periodicRectangle Lx Ly hf.continuous).toLp f
  have stepX (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (pf : PeriodicXY f Lx Ly) :
      M (J (partialX f) (smooth_partialX f sf)) = a * M (J f sf) :=
    (smooth_real_fourier_coefficients hx hy f sf pf i).1
  have stepY (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (pf : PeriodicXY f Lx Ly) :
      M (J (partialY f) (smooth_partialY f sf)) = d * M (J f sf) :=
    (smooth_real_fourier_coefficients hx hy f sf pf i).2
  have px (n : ℕ) (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (pf : PeriodicXY f Lx Ly) :
      PeriodicXY (repeatedPartialX n f) Lx Ly := by
    induction n with
    | zero => exact pf
    | succ n ih => exact periodicXY_partialX _ _ _ (repeatedPartialX_smooth n f sf) ih
  have py (n : ℕ) (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (pf : PeriodicXY f Lx Ly) :
      PeriodicXY (repeatedPartialY n f) Lx Ly := by
    induction n with
    | zero => exact pf
    | succ n ih => exact periodicXY_partialY _ _ _ (repeatedPartialY_smooth n f sf) ih
  have dx (n : ℕ) (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (pf : PeriodicXY f Lx Ly) :
      M (J (repeatedPartialX n f) (repeatedPartialX_smooth n f sf)) = a^n * M (J f sf) := by
    induction n with
    | zero => simp [repeatedPartialX]
    | succ n ih =>
      simpa only [repeatedPartialX, ih, pow_succ', mul_assoc] using
        stepX (repeatedPartialX n f) (repeatedPartialX_smooth n f sf) (px n f sf pf)
  have dy (n : ℕ) (f : ℝ × ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (pf : PeriodicXY f Lx Ly) :
      M (J (repeatedPartialY n f) (repeatedPartialY_smooth n f sf)) = d^n * M (J f sf) := by
    induction n with
    | zero => simp [repeatedPartialY]
    | succ n ih =>
      simpa only [repeatedPartialY, ih, pow_succ', mul_assoc] using
        stepY (repeatedPartialY n f) (repeatedPartialY_smooth n f sf) (py n f sf pf)
  let lhs (v : V) := M (v.val α)
  let rhs (v : V) := a^(α.val.1 : ℕ) * (d^(α.val.2 : ℕ) * M (v.val α₀))
  have cl : Continuous lhs := M.continuous.comp ((continuous_apply α).comp continuous_subtype_val)
  have cr : Continuous rhs := continuous_const.mul (continuous_const.mul
    (M.continuous.comp ((continuous_apply α₀).comp continuous_subtype_val)))
  have eq : lhs = rhs := by
    apply (denseRange_smoothPeriodicHigherSobolevLinearMap Lx Ly s).equalizer cl cr
    funext f
    let Fy := repeatedPartialY (α.val.2 : ℕ) f.val
    let Fx := repeatedPartialX (α.val.1 : ℕ) Fy
    have sfy := repeatedPartialY_smooth (α.val.2 : ℕ) f.val f.prop.1
    have sfx := repeatedPartialX_smooth (α.val.1 : ℕ) Fy sfy
    have qα : (j f).val α = J Fx sfx := by
      apply Lp.ext
      exact (smoothPeriodicHigherSobolevJet_coe Lx Ly s f α).trans
        ((continuous_memLp_periodicRectangle Lx Ly sfx.continuous).coeFn_toLp).symm
    have q₀ : (j f).val α₀ = J f.val f.prop.1 := by
      apply Lp.ext
      exact (smoothPeriodicHigherSobolevJet_coe Lx Ly s f α₀).trans
        ((continuous_memLp_periodicRectangle Lx Ly f.prop.1.continuous).coeFn_toLp).symm
    change M ((j f).val α) = a^(α.val.1 : ℕ) * (d^(α.val.2 : ℕ) * M ((j f).val α₀))
    rw [qα, q₀, dx (α.val.1 : ℕ) Fy sfy (py (α.val.2 : ℕ) f.val f.prop.1 f.prop.2)]
    exact congrArg (a^(α.val.1 : ℕ) * ·) (dy (α.val.2 : ℕ) f.val f.prop.1 f.prop.2)
  exact congrFun eq u

/-- The order-zero value coordinate determines the entire Sobolev jet. -/
theorem periodicSobolevHn_value_injective {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (s : ℕ) :
    let α₀ : PeriodicDerivativeIndex s := ⟨(0, 0), by simp⟩
    Function.Injective (fun u : periodicSobolevHn Lx Ly s => u.val α₀) := by
  intro α₀ u v h
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let C := Complex.ofRealCLM.compLpL 2 ν
  let R := Complex.reCLM.compLpL 2 ν
  let b := rectangleFourierBasis hx hy
  have rc (z : PeriodicRectangleL2 Lx Ly) : R (C z) = z := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL z, Complex.reCLM.coeFn_compLpL (C z)] with t hC hR
    rw [hR, hC]
    rfl
  apply Subtype.ext
  funext α
  have e : C (u.val α) = C (v.val α) := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    rw [periodicSobolevHn_fourier_tests hx hy s u α i, periodicSobolevHn_fourier_tests hx hy s v α i]
    exact congrArg (fun z => rectangleDerivativeMultiplier Lx (i 0) ^ α.val.1.val *
      (rectangleDerivativeMultiplier Ly (i 1) ^ α.val.2.val * ⟪b i, C z⟫_ℂ)) h
  rw [← rc (u.val α), ← rc (v.val α), e]


end DufetelleMath.MathematicalFinance
