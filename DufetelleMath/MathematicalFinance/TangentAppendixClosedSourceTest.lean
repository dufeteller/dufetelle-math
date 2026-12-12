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

end DufetelleMath.MathematicalFinance
