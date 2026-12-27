/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedFluxTest

/-! The order-`s` source tested against the closed order-`s+1` energy. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev X := PeriodicRectangleL2 1 1
private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)

private abbrev priceOrder {k : ℕ} (a : PeriodicDerivativeIndex k) := a.val.1.val
private abbrev factorOrder {k : ℕ} (a : PeriodicDerivativeIndex k) := a.val.2.val

private def derivativeIndexOfLe (i j : ℕ) {s : ℕ} (h : i+j ≤ s) : PeriodicDerivativeIndex s :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private def sourceIndex (s : ℕ) (a : PeriodicDerivativeIndex (s+1)) : PeriodicDerivativeIndex s :=
  if h : priceOrder a + factorOrder a ≤ s then
    derivativeIndexOfLe (priceOrder a) (factorOrder a) h
  else if hₓ : 0 < priceOrder a then
    derivativeIndexOfLe (priceOrder a - 1) (factorOrder a)
      (by have ha := a.prop; change priceOrder a + factorOrder a ≤ s+1 at ha; omega)
  else
    derivativeIndexOfLe (priceOrder a) (factorOrder a - 1)
      (by have ha := a.prop; change priceOrder a + factorOrder a ≤ s+1 at ha; omega)

/-- Pair with the source directly below top order. At top order the price
derivative is transferred to the weighted state if present, or the factor
derivative is transferred otherwise. -/
noncomputable def tangentAppendixClosedSourceTest (d : TorusLSVData) (s : ℕ)
    (u : H (s+2)) (f : H s) : ℝ :=
  let k := s+1
  let w := tangentAppendixClosedWeight d
  let U := periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u
  let Dx := periodicSobolevHnDx 1 1 k u
  let Dy := periodicSobolevHnDy 1 1 k u
  ∑ a : PeriodicDerivativeIndex k,
    let g := f.val (sourceIndex s a)
    let v := Analysis.lpBoundedMultiplier w (U.val a)
    if priceOrder a + factorOrder a ≤ s then ⟪v, g⟫_ℝ
    else if 0 < priceOrder a then
      -⟪Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d 0) (U.val a) +
        Analysis.lpBoundedMultiplier w (Dx.val a), g⟫_ℝ
    else
      -⟪Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d 1) (U.val a) +
        Analysis.lpBoundedMultiplier w (Dy.val a), g⟫_ℝ

/-- The order-`s` source pairing is jointly continuous. -/
theorem continuous_tangentAppendixClosedSourceTest (d : TorusLSVData) (s : ℕ) :
    Continuous (fun p : H (s+2) × H s => tangentAppendixClosedSourceTest d s p.1 p.2) := by
  let k := s+1
  let w : X →L[ℝ] X := Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d)
  let wx : X →L[ℝ] X := Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d 0)
  let wy : X →L[ℝ] X := Analysis.lpBoundedMultiplier (tangentAppendixClosedWeightDerivative d 1)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  have cEval {j : ℕ} (a : PeriodicDerivativeIndex j) : Continuous (fun u : H j => u.val a) :=
    (continuous_apply a).comp continuous_subtype_val
  apply continuous_finsetSum
  intro a _
  have c₁ : Continuous (Prod.fst : H (s+2) × H s → H (s+2)) := continuous_fst
  have c₂ : Continuous (Prod.snd : H (s+2) × H s → H s) := continuous_snd
  have cu := (cEval a).comp (R.continuous.comp c₁)
  have cx := (cEval a).comp ((periodicSobolevHnDx 1 1 k).continuous.comp c₁)
  have cy := (cEval a).comp ((periodicSobolevHnDy 1 1 k).continuous.comp c₁)
  have cf := (cEval (sourceIndex s a)).comp c₂
  by_cases h : priceOrder a + factorOrder a ≤ s
  · simpa [h, Function.comp_apply, R, w, k] using (w.continuous.comp cu).inner cf
  by_cases hx : 0 < priceOrder a
  · convert (continuous_neg.comp (((wx.continuous.comp cu).add (w.continuous.comp cx)).inner cf)) using 1
    all_goals first | infer_instance | (ext p; simp [h, hx, R, w, wx, k])
  · convert (continuous_neg.comp (((wy.continuous.comp cu).add (w.continuous.comp cy)).inner cf)) using 1
    all_goals first | infer_instance | (ext p; simp [h, hx, R, w, wy, k])

private theorem source_inner_eq_integral (u v : X) (f g : ℝ × ℝ → ℝ)
    (hu : u =ᵐ[μ] f) (hv : v =ᵐ[μ] g) :
    ⟪u,v⟫_ℝ = ∫ z, f z * g z ∂rectangleMeasure 1 1 := by
  rw [show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure], L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with z h₁ h₂
  rw [Real.inner_apply, h₁, h₂]

set_option maxHeartbeats 1300000 in
/-- The order-`s` closed source pairing agrees with the physical smooth
test, including the integration by parts at order `s+1`. -/
theorem tangentAppendixClosedSourceTest_on_smooth (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (s : ℕ) (u f : smoothPeriodicFunctions 1 1) :
    tangentAppendixClosedSourceTest d s (smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) u)
      (smoothPeriodicHigherSobolevLinearMap 1 1 s f) =
      tangentAppendixSourceTestSum (s+1) (tangentInverseFibreDensity d) u.val f.val := by
  let k := s+1
  let w := tangentInverseFibreDensity d
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s+2) u
  let jₖ := smoothPeriodicHigherSobolevLinearMap 1 1 k
  let jₛ := smoothPeriodicHigherSobolevLinearMap 1 1 s
  let ux : smoothPeriodicFunctions 1 1 :=
    ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ 1 1 u.prop.1 u.prop.2⟩
  let uy : smoothPeriodicFunctions 1 1 :=
    ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ 1 1 u.prop.1 u.prop.2⟩
  have heX : periodicSobolevHnDx 1 1 k j = jₖ ux := periodicSobolevHnDx_on_smooth 1 1 k u
  have heY : periodicSobolevHnDy 1 1 k j = jₖ uy := periodicSobolevHnDy_on_smooth 1 1 k u
  have heR : periodicSobolevHnRestrict 1 1 (Nat.le_succ k) j = jₖ u :=
    periodicSobolevHnRestrict_on_smooth 1 1 (Nat.le_succ k) u
  have hw := (tangent_torus_current_regularity d u.val u.prop.1 (by simpa only [hx, hy] using u.prop.2)).2.1
  have sw : ContDiff ℝ ∞ w := hw.1
  have pw : PeriodicXY w 1 1 := by
    change PeriodicXY (fun z => d.q z.1 / d.p z) 1 1
    simpa only [hx, hy] using hw.2
  have pZero : PeriodicXY (0 : ℝ × ℝ → ℝ) 1 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold tangentAppendixClosedSourceTest tangentAppendixSourceTestSum
  dsimp only [j, jₖ, k] at heX heY heR
  simp only [heX, heY, heR]
  refine Finset.sum_congr rfl fun a _ => ?_
  let m := priceOrder a
  let n := factorOrder a
  let v := mixedPartial (m,n) u.val
  let g := fun z => w z * v z
  have sv : ContDiff ℝ ∞ v := mixedPartial_smooth _ _ u.prop.1
  have pv : PeriodicXY v 1 1 := mixedPartial_periodicXY _ u.prop.1 u.prop.2 _ _
  have sg : ContDiff ℝ ∞ g := sw.mul sv
  have pg : PeriodicXY g 1 1 := pw.mul pv
  have hu : (jₖ u).val a =ᵐ[μ] v := smoothPeriodicHigherSobolevJet_coe 1 1 k u a
  have weighted : (Analysis.lpBoundedMultiplier (tangentAppendixClosedWeight d) ((jₖ u).val a) : X) =ᵐ[μ] g := by
    filter_upwards [Analysis.lpBoundedMultiplier_coe (tangentAppendixClosedWeight d) ((jₖ u).val a),
      tangentAppendixClosedWeight_ae d, hu] with z hd hw hz
    rw [hd, hw, hz]
  have src (b : PeriodicDerivativeIndex s) :
      (jₛ f).val b =ᵐ[μ] mixedPartial (priceOrder b,factorOrder b) f.val :=
    smoothPeriodicHigherSobolevJet_coe 1 1 s f b
  have hOrder : m+n ≤ s+1 := a.prop
  by_cases h : m+n ≤ s
  · have hf : (jₛ f).val (sourceIndex s a) =ᵐ[μ] mixedPartial (m,n) f.val := by
      simpa [sourceIndex, h, m, n, derivativeIndexOfLe] using src (sourceIndex s a)
    simpa [h, m, n] using source_inner_eq_integral _ _ _ _ weighted hf
  by_cases hp : 0 < m
  · let r := mixedPartial (m-1,n) f.val
    have hr : (jₛ f).val (sourceIndex s a) =ᵐ[μ] r := by
      simpa [sourceIndex, h, hp, m, n, r, derivativeIndexOfLe] using src (sourceIndex s a)
    have hux : (jₖ ux).val a =ᵐ[μ] partialX v := (smoothPeriodicHigherSobolevJet_coe 1 1 k ux a).trans
      (ae_of_all _ (congrFun (mixedPartial_partialX _ u.prop.1 m n)))
    have hX := tangentAppendixClosedWeightedDerivative_ae d 0 _ _ v (partialX v) hu hux
    have hX' : _ =ᵐ[μ] partialX g := hX.trans (ae_of_all _ fun z => by
      rw [partialX_smooth_mul w v sw sv]
      rfl)
    have ibp := tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one g r 0 sg
      (mixedPartial_smooth _ _ f.prop.1) contDiff_const pg
      (mixedPartial_periodicXY _ f.prop.1 f.prop.2 _ _) pZero
    have er : partialX r = mixedPartial (m,n) f.val := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
      simp only [r, hm', Nat.add_sub_cancel]
      rfl
    have eb : (∫ z, g z * mixedPartial (m,n) f.val z ∂rectangleMeasure 1 1) =
        -(∫ z, partialX g z * r z ∂rectangleMeasure 1 1) := by
      rw [← er]
      simpa [partialY] using ibp
    simpa [h, hp, m, n, ← eb] using congrArg Neg.neg (source_inner_eq_integral _ _ _ _ hX' hr)
  · let r := mixedPartial (m,n-1) f.val
    have hr : (jₛ f).val (sourceIndex s a) =ᵐ[μ] r := by
      simpa [sourceIndex, h, hp, m, n, r, derivativeIndexOfLe] using src (sourceIndex s a)
    have huy : (jₖ uy).val a =ᵐ[μ] partialY v := (smoothPeriodicHigherSobolevJet_coe 1 1 k uy a).trans
      (ae_of_all _ (congrFun (mixedPartial_partialY _ u.prop.1 m n)))
    have hY := tangentAppendixClosedWeightedDerivative_ae d 1 _ _ v (partialY v) hu huy
    have hY' : _ =ᵐ[μ] partialY g := hY.trans (ae_of_all _ fun z => by
      rw [partialY_smooth_mul w v sw sv]
      split
      · rename_i e
        exact ((show (1 : Fin 2) ≠ 0 by decide) e).elim
      · rfl)
    have ibp := tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one g 0 r sg contDiff_const
      (mixedPartial_smooth _ _ f.prop.1) pg pZero
      (mixedPartial_periodicXY _ f.prop.1 f.prop.2 _ _)
    have er : partialY r = mixedPartial (m,n) f.val := by
      obtain ⟨n', hn'⟩ : ∃ n', n = n'+1 := ⟨n-1, by omega⟩
      have hm : m = 0 := by omega
      simp only [r, hm, hn', Nat.add_sub_cancel]
      rfl
    have eb : (∫ z, g z * mixedPartial (m,n) f.val z ∂rectangleMeasure 1 1) =
        -(∫ z, partialY g z * r z ∂rectangleMeasure 1 1) := by
      rw [← er]
      simpa [partialX] using ibp
    simpa [h, hp, m, n, ← eb] using congrArg Neg.neg (source_inner_eq_integral _ _ _ _ hY' hr)

set_option maxHeartbeats 1300000 in
/-- The order-`s` source norm bounds the tested source on the closed
spatial graph with the same factor as on the smooth core. -/
theorem abs_tangentAppendixClosedSourceTest_le (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (s : ℕ) (u : H (s+2)) (f : H s) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity d z| ≤ W)
    (hwx : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity d) z| ≤ W)
    (hwy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity d) z| ≤ W) :
    let k := s+1
    let A := tangentAppendixClosedStateNorm k (periodicSobolevHnRestrict 1 1 (Nat.le_succ k) u)
    let D := tangentAppendixClosedGradientNorm k u
    |tangentAppendixClosedSourceTest d s u f| ≤ 2 * tangentAppendixSourceFactor k * W * ‖f‖ * (A+D) := by
  intro k A D
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ k)
  let α := fun v => tangentAppendixClosedStateNorm k (R v)
  let δ := tangentAppendixClosedGradientNorm k
  let c := tangentAppendixSourceFactor k
  let S := fun p : H (s+2) × H s => tangentAppendixClosedSourceTest d s p.1 p.2
  have cA : Continuous α := (continuous_tangentAppendixClosedStateNorm k).comp R.continuous
  have cD : Continuous δ := continuous_tangentAppendixClosedGradientNorm k
  have cS : Continuous S := continuous_tangentAppendixClosedSourceTest d s
  have cl : IsClosed {p : H (s+2) × H s | |S p| ≤ 2 * c * W * ‖p.2‖ * (α p.1 + δ p.1)} :=
    isClosed_le (continuous_abs.comp cS) ((continuous_const.mul continuous_snd.norm).mul
      ((cA.comp continuous_fst).add (cD.comp continuous_fst)))
  have dense := (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)).prodMap
    (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 s)
  refine dense.induction_on (u,f) (p := fun p => |S p| ≤ 2 * c * W * ‖p.2‖ * (α p.1 + δ p.1)) cl ?_
  rintro ⟨v, g⟩
  let w := tangentInverseFibreDensity d
  have hwreg := (tangent_torus_current_regularity d v.val v.prop.1 (by simpa only [hx, hy] using v.prop.2)).2.1
  have sw : ContDiff ℝ ∞ w := hwreg.1
  have pw : PeriodicXY w 1 1 := by
    change PeriodicXY (fun z => d.q z.1 / d.p z) 1 1
    simpa only [hx, hy] using hwreg.2
  simp only [Prod.map_apply, S, tangentAppendixClosedSourceTest_on_smooth d hx hy,
    α, δ, R, k, periodicSobolevHnRestrict_on_smooth, tangentAppendixClosedStateNorm_on_smooth,
    tangentAppendixClosedGradientNorm_on_smooth]
  exact abs_tangentAppendixSourceTestSum_le s v g w sw pw W hW hw hwx hwy

noncomputable section

private abbrev Weight := BoundedContinuousFunction (ℝ × ℝ) ℝ

local instance sourceCoordinateNorm (k : ℕ) : NormedAddCommGroup (H k →L[ℝ] X) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H k) X inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance sourceDualNorm (s : ℕ) : NormedAddCommGroup (H s →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H s) ℝ inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance sourceFormNorm (s : ℕ) : NormedAddCommGroup (H (s+2) →L[ℝ] H s →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s+2)) (H s →L[ℝ] ℝ) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

private noncomputable def derivativeCoordinate {k : ℕ} (a : PeriodicDerivativeIndex k) :
    H k →L[ℝ] X :=
  (ContinuousLinearMap.proj a).comp (periodicSobolevHn 1 1 k).subtypeL

private noncomputable def tangentAppendixClosedSourceStateCoordinate (s : ℕ) (w wx wy : Weight)
    (a : PeriodicDerivativeIndex (s+1)) : H (s+2) →L[ℝ] X :=
  let v := (derivativeCoordinate a).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)))
  let x := (derivativeCoordinate a).comp (periodicSobolevHnDx 1 1 (s+1))
  let y := (derivativeCoordinate a).comp (periodicSobolevHnDy 1 1 (s+1))
  if priceOrder a + factorOrder a ≤ s then (Analysis.lpBoundedMultiplier w).comp v
  else if 0 < priceOrder a then
    -((Analysis.lpBoundedMultiplier wx).comp v + (Analysis.lpBoundedMultiplier w).comp x)
  else
    -((Analysis.lpBoundedMultiplier wy).comp v + (Analysis.lpBoundedMultiplier w).comp y)

/-- The weak source test as a bounded bilinear map, with an independent
bounded coefficient for the weight and each of its first derivatives. -/
noncomputable def tangentAppendixClosedSourceForm (s : ℕ) (w wx wy : Weight) :
    H (s+2) →L[ℝ] H s →L[ℝ] ℝ :=
  ∑ a : PeriodicDerivativeIndex (s+1),
    (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).bilinearComp
      (tangentAppendixClosedSourceStateCoordinate s w wx wy a) (derivativeCoordinate (sourceIndex s a))

/-- The bilinear map with the physical weight and its derivatives gives
the previously defined closed source test. -/
theorem tangentAppendixClosedSourceForm_apply (d : TorusLSVData) (s : ℕ) (u : H (s+2)) (f : H s) :
    tangentAppendixClosedSourceForm s (tangentAppendixClosedWeight d)
      (tangentAppendixClosedWeightDerivative d 0) (tangentAppendixClosedWeightDerivative d 1) u f =
        tangentAppendixClosedSourceTest d s u f := by
  simp only [tangentAppendixClosedSourceForm, tangentAppendixClosedSourceTest,
    sum_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold tangentAppendixClosedSourceStateCoordinate
  split
  · rfl
  · split <;> simp only [neg_apply, add_apply,
      ContinuousLinearMap.comp_apply, inner_neg_left, derivativeCoordinate,
      ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1300000 in
/-- Uniform-norm continuity of the weight and its gradients gives
operator-norm continuity of the tested source along a parameter path. -/
theorem continuous_tangentAppendixClosedSourceForm {P : Type*} [TopologicalSpace P]
    (s : ℕ) (w wx wy : P → Weight) (cw : Continuous w) (cx : Continuous wx) (cy : Continuous wy) :
    Continuous (fun p => tangentAppendixClosedSourceForm s (w p) (wx p) (wy p)) := by
  have C : Continuous (Analysis.lpBoundedMultiplier (μ := μ) (p := 2)) :=
    Analysis.lipschitz_lpBoundedMultiplier.continuous
  let k := s+1
  unfold tangentAppendixClosedSourceForm
  refine continuous_finsetSum _ fun a _ => ?_
  let I : X →L[ℝ] H s →L[ℝ] ℝ :=
    (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.id ℝ X)
      (derivativeCoordinate (sourceIndex s a))
  have e (p : P) :
      (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).bilinearComp
        (tangentAppendixClosedSourceStateCoordinate s (w p) (wx p) (wy p) a)
        (derivativeCoordinate (sourceIndex s a)) =
      I.comp (tangentAppendixClosedSourceStateCoordinate s (w p) (wx p) (wy p) a) := by
    ext x y
    rfl
  simp only [e]
  let L : (H (s+2) →L[ℝ] X) →L[ℝ] H (s+2) →L[ℝ] H s →L[ℝ] ℝ :=
    ContinuousLinearMap.compL ℝ (H (s+2)) X (H s →L[ℝ] ℝ) I
  change Continuous (fun p => L (tangentAppendixClosedSourceStateCoordinate s (w p) (wx p) (wy p) a))
  refine L.continuous.comp' ?_
  let v := (derivativeCoordinate a).comp (periodicSobolevHnRestrict 1 1 (Nat.le_succ k))
  let x := (derivativeCoordinate a).comp (periodicSobolevHnDx 1 1 k)
  let y := (derivativeCoordinate a).comp (periodicSobolevHnDy 1 1 k)
  have cW (a : P → Weight) (ca : Continuous a) (D : H (s+2) →L[ℝ] X) :
      Continuous (fun p => (Analysis.lpBoundedMultiplier (a p)).comp D) := by
    have c : Continuous (fun p : P => (Analysis.lpBoundedMultiplier (a p) : X →L[ℝ] X)) :=
      C.comp' ca
    exact c.clm_comp_const D
  by_cases h : priceOrder a + factorOrder a ≤ s
  · simpa [tangentAppendixClosedSourceStateCoordinate, h, k, v] using cW w cw v
  by_cases hx : 0 < priceOrder a
  · have hc : Continuous (fun p => -((Analysis.lpBoundedMultiplier (wx p)).comp v +
          (Analysis.lpBoundedMultiplier (w p)).comp x)) :=
      continuous_neg.comp' ((cW wx cx v).add (cW w cw x))
    simpa [tangentAppendixClosedSourceStateCoordinate, h, hx, k, v, x] using hc
  · have hc : Continuous (fun p => -((Analysis.lpBoundedMultiplier (wy p)).comp v +
          (Analysis.lpBoundedMultiplier (w p)).comp y)) :=
      continuous_neg.comp' ((cW wy cy v).add (cW w cw y))
    simpa [tangentAppendixClosedSourceStateCoordinate, h, hx, k, v, y] using hc

private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

private theorem continuous_clamped_field {P : Type*} [TopologicalSpace P] {f : P → ℝ × ℝ → ℝ}
    (cf : Continuous (fun p : P × (ℝ × ℝ) => f p.1 p.2)) :
    let F : C(P × Cell, ℝ) :=
      ⟨fun p => f p.1 p.2.val, cf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
    Continuous (fun p => unitRectangleExtension (F.curry p)) := by
  intro F
  exact unitRectangleExtension.continuous.comp F.curry.continuous

/-- The clamped Sobolev weight depends continuously on the physical
primitive path in the supremum norm. -/
theorem continuous_tangentAppendixClosedWeight {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData)
    (hy : ∀ p, (d p).Ly = 1) (hd : TangentPrimitiveContinuity d) :
    Continuous (fun p => tangentAppendixClosedWeight (d p)) := by
  exact continuous_clamped_field (f := fun p z => tangentInverseFibreDensity (d p) z)
    (tangentInverseFibreDensity_jet_continuity d 1 hy hd).value

/-- The clamped first derivatives of the Sobolev weight depend continuously
on the primitive path in the supremum norm. -/
theorem continuous_tangentAppendixClosedWeightDerivative {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData)
    (hy : ∀ p, (d p).Ly = 1) (hd : TangentPrimitiveContinuity d) (i : Fin 2) :
    Continuous (fun p => tangentAppendixClosedWeightDerivative (d p) i) := by
  have h := tangentInverseFibreDensity_jet_continuity d 1 hy hd
  by_cases hi : i = 0
  · have c := continuous_clamped_field (f := fun p z => partialX (tangentInverseFibreDensity (d p)) z) h.dx
    refine c.congr fun p => ?_
    simp only [tangentAppendixClosedWeightDerivative, hi, ite_true]
    congr 1
  · have c := continuous_clamped_field (f := fun p z => partialY (tangentInverseFibreDensity (d p)) z) h.dy
    refine c.congr fun p => ?_
    simp only [tangentAppendixClosedWeightDerivative, hi, ite_false]
    congr 1

/-- The order-`s` weak source form varies continuously along the physical
path. This uses the inverse conditional density and its two first spatial
derivatives as bounded multipliers. -/
theorem continuous_tangentAppendixClosedPhysicalSourceForm {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (s : ℕ) (d : P → TorusLSVData)
    (hy : ∀ p, (d p).Ly = 1) (hd : TangentPrimitiveContinuity d) :
    Continuous (fun p => tangentAppendixClosedSourceForm s (tangentAppendixClosedWeight (d p))
      (tangentAppendixClosedWeightDerivative (d p) 0) (tangentAppendixClosedWeightDerivative (d p) 1)) :=
  continuous_tangentAppendixClosedSourceForm s _ _ _ (continuous_tangentAppendixClosedWeight d hy hd)
    (continuous_tangentAppendixClosedWeightDerivative d hy hd 0)
    (continuous_tangentAppendixClosedWeightDerivative d hy hd 1)

end
end DufetelleMath.MathematicalFinance
