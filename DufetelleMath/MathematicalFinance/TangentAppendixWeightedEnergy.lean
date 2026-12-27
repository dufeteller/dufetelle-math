/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixCurrentBudget

/-! The explicit Appendix A weighted balance for smooth periodic tangent paths. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev ν := rectangleMeasure 1 1
private noncomputable abbrev ν' := (cellMeasure 1).prod (cellMeasure 1)

private theorem unitMeasure_eq : ν = ν' := by simp [ν, ν', rectangleMeasure, cellMeasure]

private theorem testCoordinates_le (v : ℝ × ℝ → ℝ) (sv : ContDiff ℝ ∞ v) (pv : PeriodicXY v 1 1) :
    let J := smoothPeriodicSobolevTest v sv pv
    lpNorm v 2 ν ≤ ‖J‖ ∧ lpNorm (partialX v) 2 ν ≤ ‖J‖ ∧ lpNorm (partialY v) 2 ν ≤ ‖J‖ := by
  intro J
  have ev : J.val.1 =ᵐ[ν'] v := (continuous_memLp_periodicRectangle 1 1 sv.continuous).coeFn_toLp
  have ex : J.val.2.1 =ᵐ[ν'] partialX v :=
    (continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ sv).continuous).coeFn_toLp
  have ey : J.val.2.2 =ᵐ[ν'] partialY v :=
    (continuous_memLp_periodicRectangle 1 1 (smooth_partialY _ sv).continuous).coeFn_toLp
  rw [← norm_periodicRectangleL2_eq_lpNorm_of_ae ev, ← norm_periodicRectangleL2_eq_lpNorm_of_ae ex, ← norm_periodicRectangleL2_eq_lpNorm_of_ae ey]
  change ‖J.val.1‖ ≤ ‖J.val‖ ∧ ‖J.val.2.1‖ ≤ ‖J.val‖ ∧ ‖J.val.2.2‖ ≤ ‖J.val‖
  exact ⟨norm_fst_le _, (norm_fst_le _).trans (norm_snd_le _), (norm_snd_le _).trans (norm_snd_le _)⟩

/-- The order-`s` source norm controls its mixed derivatives up to order
`s+1` in the test pairing. At top order, one derivative falls on the test. -/
theorem abs_tangentAppendixSourceTest_le (s m n : ℕ) (hmn : m + n ≤ s + 1)
    (f v : smoothPeriodicFunctions 1 1) :
    |∫ z, v.val z * mixedPartial (m,n) f.val z ∂ν| ≤
      ‖smoothPeriodicHigherSobolevLinearMap 1 1 s f‖ * ‖smoothPeriodicSobolevLinearJet 1 1 v‖ := by
  let F := ‖smoothPeriodicHigherSobolevLinearMap 1 1 s f‖
  let V := ‖smoothPeriodicSobolevLinearJet 1 1 v‖
  have vN : lpNorm v.val 2 ν ≤ V ∧ lpNorm (partialX v.val) 2 ν ≤ V ∧ lpNorm (partialY v.val) 2 ν ≤ V :=
    testCoordinates_le v.val v.prop.1 v.prop.2
  have ns (i j : ℕ) (h : i + j ≤ s) : lpNorm (mixedPartial (i,j) f.val) 2 ν ≤ F :=
    lpNorm_mixedPartial_le_smoothPeriodicHigherSobolev_norm s f i j h
  have integral_le (u : ℝ × ℝ → ℝ) (cu : Continuous u) (hu : lpNorm u 2 ν ≤ V)
      (i j : ℕ) (h : i + j ≤ s) : |∫ z, u z * mixedPartial (i,j) f.val z ∂ν| ≤ F * V := by
    refine (tangent_abs_integral_product_le (rectangle_continuous_memLp_two 1 1 _ cu)
      (rectangle_continuous_memLp_two 1 1 _ (mixedPartial_smooth _ _ f.prop.1).continuous)).trans ?_
    rw [mul_comm F V]
    exact mul_le_mul hu (ns i j h) lpNorm_nonneg (norm_nonneg _)
  by_cases h : m+n ≤ s
  · exact integral_le v.val v.prop.1.continuous vN.1 m n h
  have per₀ : PeriodicXY (0 : ℝ × ℝ → ℝ) 1 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cases m with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      let g := mixedPartial (0,n) f.val
      have sg : ContDiff ℝ ∞ g := mixedPartial_smooth _ _ f.prop.1
      have pg : PeriodicXY g 1 1 := mixedPartial_periodicXY _ f.prop.1 f.prop.2 _ _
      have ibp := tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one v.val 0 g
        v.prop.1 contDiff_const sg v.prop.2 per₀ pg
      have ibp' : (∫ z, v.val z * partialY g z ∂ν) = -(∫ z, partialY v.val z * g z ∂ν) := by
        simpa [partialX] using ibp
      change |∫ z, v.val z * partialY g z ∂ν| ≤ _
      rw [ibp', abs_neg]
      exact integral_le (partialY v.val) (smooth_partialY _ v.prop.1).continuous vN.2.2 0 n (by omega)
  | succ m =>
    let g := mixedPartial (m,n) f.val
    have sg : ContDiff ℝ ∞ g := mixedPartial_smooth _ _ f.prop.1
    have pg : PeriodicXY g 1 1 := mixedPartial_periodicXY _ f.prop.1 f.prop.2 _ _
    have ibp := tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one v.val g 0
      v.prop.1 sg contDiff_const v.prop.2 pg per₀
    have ibp' : (∫ z, v.val z * partialX g z ∂ν) = -(∫ z, partialX v.val z * g z ∂ν) := by
      simpa [partialY] using ibp
    change |∫ z, v.val z * partialX g z ∂ν| ≤ _
    rw [ibp', abs_neg]
    exact integral_le (partialX v.val) (smooth_partialX _ v.prop.1).continuous vN.2.1 m n (by omega)

/-- The factor from Cauchy-Schwarz over the source derivative indices in
Appendix A. -/
noncomputable def tangentAppendixSourceFactor (k : ℕ) : ℝ :=
  Real.sqrt (Fintype.card (PeriodicDerivativeIndex k) : ℝ)

/-- Source evaluation in the weights of the mixed spatial energy. -/
noncomputable def tangentAppendixSourceTestSum (k : ℕ) (w u f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k,
    let M := mixedPartial (a.val.1.val,a.val.2.val)
    ∫ z, (w z * M u z) * M f z ∂ν

set_option maxHeartbeats 1300000 in
/-- All source tests at order `s+1` are controlled by the order-`s`
Sobolev source norm. The lost derivative is transferred to the weighted
test by periodic integration by parts. -/
theorem abs_tangentAppendixSourceTestSum_le (s : ℕ) (u f : smoothPeriodicFunctions 1 1)
    (w : ℝ × ℝ → ℝ) (sw : ContDiff ℝ ∞ w) (pw : PeriodicXY w 1 1)
    (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ᵐ z ∂ν, |w z| ≤ W) (hwx : ∀ᵐ z ∂ν, |partialX w z| ≤ W) (hwy : ∀ᵐ z ∂ν, |partialY w z| ≤ W) :
    let k := s + 1
    let F := ‖smoothPeriodicHigherSobolevLinearMap 1 1 s f‖
    let A := tangentAppendixStateNorm k u.val
    let D := tangentAppendixGradientNorm k u.val
    |tangentAppendixSourceTestSum k w u.val f.val| ≤ 2 * tangentAppendixSourceFactor k * W * F * (A + D) := by
  intro k F A D
  let M (a : PeriodicDerivativeIndex k) := mixedPartial (a.val.1.val, a.val.2.val)
  let U (a : PeriodicDerivativeIndex k) := M a u.val
  let aNorm (a : PeriodicDerivativeIndex k) := lpNorm (U a) 2 ν
  let dNorm (a : PeriodicDerivativeIndex k) := Real.sqrt ((lpNorm (partialX (U a)) 2 ν)^2 + (lpNorm (partialY (U a)) 2 ν)^2)
  let E (a : PeriodicDerivativeIndex k) := ∫ z, (w z * U a z) * M a f.val z ∂ν
  have hw' : ∀ᵐ z ∂ν', ‖w z‖ ≤ W := by simpa only [← unitMeasure_eq, Real.norm_eq_abs] using hw
  have hwx' : ∀ᵐ z ∂ν', ‖partialX w z‖ ≤ W := by simpa only [← unitMeasure_eq, Real.norm_eq_abs] using hwx
  have hwy' : ∀ᵐ z ∂ν', ‖partialY w z‖ ≤ W := by simpa only [← unitMeasure_eq, Real.norm_eq_abs] using hwy
  have point (a : PeriodicDerivativeIndex k) : |E a| ≤ 2 * W * F * (aNorm a + dNorm a) := by
    have su : ContDiff ℝ ∞ (U a) := mixedPartial_smooth _ _ u.prop.1
    have pu : PeriodicXY (U a) 1 1 := mixedPartial_periodicXY _ u.prop.1 u.prop.2 _ _
    let v : smoothPeriodicFunctions 1 1 := ⟨fun z => w z * U a z, sw.mul su, pw.mul pu⟩
    have hb := abs_tangentAppendixSourceTest_le s a.val.1.val a.val.2.val a.prop f v
    have hv : ‖smoothPeriodicSobolevLinearJet 1 1 v‖ ≤ (2 * W) * (aNorm a + dNorm a) :=
      (norm_weighted_smoothPeriodicSobolevTest_le 1 1 w (U a) sw su pw pu W hW hw' hwx' hwy').trans
        (mul_le_mul_of_nonneg_left (norm_smoothPeriodicSobolevTest_le_spatial_norm (U a) su pu) (by positivity))
    calc
      |E a| ≤ F * ‖smoothPeriodicSobolevLinearJet 1 1 v‖ := hb
      _ ≤ F * ((2 * W) * (aNorm a + dNorm a)) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = _ := by ring
  have eD : Real.sqrt (∑ a, dNorm a ^ 2) = D := by
    change Real.sqrt _ = tangentAppendixGradientNorm k u.val
    unfold tangentAppendixGradientNorm
    congr 1
    exact Finset.sum_congr rfl fun a _ => Real.sq_sqrt (by positivity)
  have hcas (g : PeriodicDerivativeIndex k → ℝ) :
      (∑ a, g a) ≤ tangentAppendixSourceFactor k * Real.sqrt (∑ a, g a ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, tangentAppendixSourceFactor]
      using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => 1) g
  have ha : (∑ a, aNorm a) ≤ tangentAppendixSourceFactor k * A := hcas aNorm
  have hd : (∑ a, dNorm a) ≤ tangentAppendixSourceFactor k * D := by rw [← eD]; exact hcas dNorm
  change |∑ a, E a| ≤ _
  calc
    _ ≤ ∑ a, |E a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (2 * W * F) * (aNorm a + dNorm a) := Finset.sum_le_sum fun a _ => point a
    _ = (2 * W * F) * ((∑ a, aNorm a) + ∑ a, dNorm a) := by
      rw [← Finset.mul_sum Finset.univ (fun a => aNorm a + dNorm a) (2 * W * F), Finset.sum_add_distrib]
    _ ≤ (2 * W * F) * (tangentAppendixSourceFactor k * A + tangentAppendixSourceFactor k * D) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hd) (by positivity)
    _ = _ := by ring

/-- The term from the derivative of the inverse reference density in the
energy derivative. -/
noncomputable def tangentAppendixWeightTimeSum (k : ℕ) (dw u : ℝ × ℝ → ℝ) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k,
    let M := mixedPartial (a.val.1.val,a.val.2.val)
    ∫ z, dw z * (M u z)^2 ∂ν

/-- The weighted time term needs only one time derivative of the weight. -/
theorem tangentAppendixWeightTimeSum_le (k : ℕ) (u dw : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (cdw : Continuous dw) (τ : ℝ) (hdw : ∀ᵐ z ∂ν, dw z ≤ τ) :
    tangentAppendixWeightTimeSum k dw u ≤ τ * tangentAppendixStateNorm k u ^ 2 := by
  let v (a : PeriodicDerivativeIndex k) := mixedPartial (a.val.1.val,a.val.2.val) u
  let A (a : PeriodicDerivativeIndex k) := lpNorm (v a) 2 ν
  have hA : tangentAppendixStateNorm k u ^ 2 = ∑ a, A a ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hA, Finset.mul_sum]
  unfold tangentAppendixWeightTimeSum
  refine Finset.sum_le_sum fun a _ => ?_
  have cv : Continuous (v a) := (mixedPartial_smooth _ _ su).continuous
  have ev : (A a)^2 = ∫ z, (v a z)^2 ∂ν :=
    lpNorm_two_sq_eq _ (rectangle_continuous_memLp_two 1 1 _ cv)
  rw [ev, ← integral_const_mul]
  have d1 : Continuous (fun z => dw z * (v a z)^2) := cdw.mul (cv.pow 2)
  have d2 : Continuous (fun z => τ * (v a z)^2) := continuous_const.mul (cv.pow 2)
  apply integral_mono_ae
    (continuous_rect_integrable 1 1 (fun x y => dw (x,y) * (v a (x,y))^2) d1)
    (continuous_rect_integrable 1 1 (fun x y => τ * (v a (x,y))^2) d2)
  exact hdw.mono fun z hz => mul_le_mul_of_nonneg_right hz (sq_nonneg _)

/-- The two physical differentiated fluxes paired with the gradient of the
weighted derivative of the state. -/
noncomputable def tangentAppendixFullFluxTestSum (d : TorusLSVData) (k : ℕ) (w u : ℝ × ℝ → ℝ) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k,
    let M := mixedPartial (a.val.1.val,a.val.2.val)
    let v := fun z => w z * M u z
    (∫ z, partialX v z * M (tangentPriceCurrent d u) z ∂ν) +
      ∫ z, partialY v z * M (tangentFactorCurrent d u) z ∂ν

/-- The principal part of the weighted pairing in the mixed spatial
energy. -/
noncomputable def tangentAppendixPrincipalTestSum (d : TorusLSVData) (k : ℕ) (w u : ℝ × ℝ → ℝ) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k,
    let v := mixedPartial (a.val.1.val,a.val.2.val) u
    ∫ z, w z * partialX v z * tangentPrincipalPriceCurrent d v z +
      w z * partialY v z * tangentPrincipalFactorCurrent d v z ∂ν

private theorem smooth_principal_currents (d : TorusLSVData) (v : ℝ × ℝ → ℝ) (sv : ContDiff ℝ ∞ v)
    (pv : PeriodicXY v d.Lx d.Ly) :
    ContDiff ℝ ∞ (tangentPrincipalPriceCurrent d v) ∧ ContDiff ℝ ∞ (tangentPrincipalFactorCurrent d v) := by
  let k := tangentMomentKernel d.Ly d.p d.V
  have sk : ContDiff ℝ ∞ k := (tangent_torus_current_regularity d v sv pv).1.1
  have sx := smooth_partialX v sv
  have sy := smooth_partialY v sv
  have sC : ContDiff ℝ ∞ (tangentMixedMultiplier d) :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have sD := (smooth_marginal d.Ly _ (sk.mul sx)).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
  exact ⟨((d.smooth_aw.div_const 2).mul (sx.sub (d.sp.mul sD))).add (sC.mul sy),
    (((d.seta.comp contDiff_snd).pow 2).div_const 2).mul sy⟩

set_option maxHeartbeats 1300000 in
/-- The tested flux pairing splits into its principal contribution and the
weighted test error. -/
theorem tangentAppendixFullFluxTestSum_eq (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (k : ℕ) (u : smoothPeriodicFunctions 1 1) (w : ℝ × ℝ → ℝ) (sw : ContDiff ℝ ∞ w) :
    tangentAppendixFullFluxTestSum d k w u.val =
      tangentAppendixPrincipalTestSum d k w u.val + tangentAppendixTestFluxErrorSum d k w u.val := by
  unfold tangentAppendixFullFluxTestSum tangentAppendixPrincipalTestSum tangentAppendixTestFluxErrorSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let M := mixedPartial (a.val.1.val,a.val.2.val)
  let v := M u.val
  let G := fun z => w z * v z
  let X := M (tangentPriceCurrent d u.val)
  let Y := M (tangentFactorCurrent d u.val)
  let PX := tangentPrincipalPriceCurrent d v
  let PY := tangentPrincipalFactorCurrent d v
  let T₁ := fun z => partialX G z * X z
  let T₂ := fun z => partialY G z * Y z
  let P₁ := fun z => w z * partialX v z * PX z
  let P₂ := fun z => w z * partialY v z * PY z
  have sv : ContDiff ℝ ∞ v := mixedPartial_smooth _ _ u.prop.1
  have sg : ContDiff ℝ ∞ G := sw.mul sv
  have up : PeriodicXY u.val d.Lx d.Ly := by simpa only [hx,hy] using u.prop.2
  have vp : PeriodicXY v d.Lx d.Ly := mixedPartial_periodicXY _ u.prop.1 up _ _
  have reg := tangent_torus_current_regularity d u.val u.prop.1 up
  have sX : ContDiff ℝ ∞ X := mixedPartial_smooth _ _ reg.2.2.1.1
  have sY : ContDiff ℝ ∞ Y := mixedPartial_smooth _ _ reg.2.2.2.1
  have hP := smooth_principal_currents d v sv vp
  have rect (V : ℝ × ℝ → ℝ) (cV : Continuous V) : Integrable V ν :=
    continuous_rect_integrable 1 1 (fun x y => V (x,y)) cV
  have iT₁ := rect T₁ ((smooth_partialX _ sg).continuous.mul sX.continuous)
  have iT₂ := rect T₂ ((smooth_partialY _ sg).continuous.mul sY.continuous)
  have iP₁ := rect P₁ ((sw.continuous.mul (smooth_partialX _ sv).continuous).mul hP.1.continuous)
  have iP₂ := rect P₂ ((sw.continuous.mul (smooth_partialY _ sv).continuous).mul hP.2.continuous)
  change (∫ z, T₁ z ∂ν) + (∫ z, T₂ z ∂ν) =
    (∫ z, P₁ z + P₂ z ∂ν) + ((∫ z, T₁ z - P₁ z ∂ν) + (∫ z, T₂ z - P₂ z ∂ν))
  rw [integral_add iP₁ iP₂, integral_sub iT₁ iP₁, integral_sub iT₂ iP₂]
  ring

/-- The energy derivative at a smooth time slice, expressed by the full
flux and source tested against the inverse reference density. -/
noncomputable def tangentAppendixEnergyRate (d : TorusLSVData) (k : ℕ) (dw u f : ℝ × ℝ → ℝ) : ℝ :=
  let w := tangentInverseFibreDensity d
  2 * tangentAppendixSourceTestSum k w u f - 2 * tangentAppendixFullFluxTestSum d k w u +
    tangentAppendixWeightTimeSum k dw u

set_option maxHeartbeats 2200000 in
/-- The full smooth spatial energy rate satisfies the Appendix A budget
with the displayed `g₀` and `K`. This is the rate obtained by testing the
differentiated equation. -/
theorem tangent_appendix_energyRate_le (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (ρmax a₀ m₀ η₀ P J₀ M₀ M : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax)
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hP : 0 < P) (hJ₀ : 0 < J₀)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d.p z / d.q z.1 ≤ P)
    (hJ : ∀ x ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, (d.p (x,y) / d.q x) * (d.w (x,y))⁻¹) ≤ J₀)
    (hM₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |d.w z| ≤ M₀)
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |partialY (tangentMixedMultiplier d) z| ≤ M)
    (s : ℕ) (u f : smoothPeriodicFunctions 1 1) (hz : marginal 1 u.val = 0)
    (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ l i j, i + j ≤ s + 1 → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w l) z| ≤ B l i j)
    (W τ : ℝ) (hW : 0 ≤ W) (hτ : 0 ≤ τ)
    (hw : ∀ᵐ z ∂ν, |tangentInverseFibreDensity d z| ≤ W)
    (hwx : ∀ᵐ z ∂ν, |partialX (tangentInverseFibreDensity d) z| ≤ W)
    (hwy : ∀ᵐ z ∂ν, |partialY (tangentInverseFibreDensity d) z| ≤ W)
    (dw : ℝ × ℝ → ℝ) (cdw : Continuous dw) (hdw : ∀ᵐ z ∂ν, dw z ≤ τ) :
    let k := s + 1
    let A := tangentAppendixStateNorm k u.val
    let D := tangentAppendixGradientNorm k u.val
    let F := ‖smoothPeriodicHigherSobolevLinearMap 1 1 s f‖
    let g₀ := tangentAppendixGradientCoefficient (1 - ρmax) P a₀ m₀ J₀ η₀
    let K := tangentAppendixEnergyCoefficient W (periodicPhysicalPrincipalFluxBound d)
      (tangentPhysicalFluxRemainderBudget k B) (tangentAppendixSourceFactor k) (M₀ * M) τ
    0 < g₀ ∧ tangentAppendixEnergyRate d k dw u.val f.val / 2 + g₀ * D^2 ≤
      K * (A^2 + A * D + (A + D) * F) := by
  intro k A D F g₀ K
  let w := tangentInverseFibreDensity d
  have up : PeriodicXY u.val d.Lx d.Ly := by simpa only [hx,hy] using u.prop.2
  have reg := (tangent_torus_current_regularity d u.val u.prop.1 up).2.1
  have sw : ContDiff ℝ ∞ w := reg.1
  have pw : PeriodicXY w 1 1 := by
    have hpw : PeriodicXY w d.Lx d.Ly := reg.2
    rwa [hx,hy] at hpw
  have eπ (z : ℝ × ℝ) : (d.p z / d.q z.1)⁻¹ = w z := inv_div _ _
  have hprincipal := tangent_appendix_principal_torus_sum d hy ρmax a₀ m₀ η₀ P J₀ M₀ M hρmax hρ
    ha₀ hm₀ hη₀ hP hJ₀ ha hη hm hπ hJ hM₀ hM k u.val u.prop.1 u.prop.2 hz
  have hcoerce : g₀ * D^2 ≤ tangentAppendixPrincipalTestSum d k w u.val + M₀ * M * (A * D) := by
    have h := hprincipal.2
    simp only [eπ] at h
    exact h
  have herr := abs_tangentAppendixTestFluxErrorSum_le d hx hy k u hz w sw W hW hw hwx hwy B hB
  have hsrc := abs_tangentAppendixSourceTestSum_le s u f w sw pw W hW hw hwx hwy
  have htime := tangentAppendixWeightTimeSum_le k u.val dw u.prop.1 cdw τ hdw
  have hMprod : 0 ≤ M₀ * M := by
    have h : (0,0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    exact mul_nonneg ((abs_nonneg _).trans (hM₀ _ h)) ((abs_nonneg _).trans (hM _ h))
  let P₀ := periodicPhysicalPrincipalFluxBound d
  let R := tangentPhysicalFluxRemainderBudget k B
  let c := tangentAppendixSourceFactor k
  have hR : 0 ≤ R := tangentPhysicalFluxRemainderBudget_nonneg_of_jet_bound d hx hy k B hB
  have hP₀ : 0 ≤ P₀ := (norm_nonneg _).trans (norm_periodicPhysicalPrincipalFlux_le d)
  have source : tangentAppendixSourceTestSum k w u.val f.val ≤ 2 * c * W * F * (A + D) :=
    (le_abs_self _).trans hsrc
  have remainder : - (W * A * (2 * P₀ * D + R * A) + W * R * A * D) ≤
      tangentAppendixTestFluxErrorSum d k w u.val := (neg_le_neg herr).trans (neg_abs_le _)
  have rate : tangentAppendixEnergyRate d k dw u.val f.val / 2 + g₀ * D^2 ≤
      (M₀ * M) * A * D + W * A * (2 * P₀ * D + R * A) + W * R * A * D +
        2 * c * W * F * (A + D) + τ * A^2 := by
    change (2 * tangentAppendixSourceTestSum k w u.val f.val -
      2 * tangentAppendixFullFluxTestSum d k w u.val + tangentAppendixWeightTimeSum k dw u.val) / 2 + g₀ * D^2 ≤ _
    rw [tangentAppendixFullFluxTestSum_eq d hx hy k u w sw]
    have ht : tangentAppendixWeightTimeSum k dw u.val ≤ τ * A^2 := htime
    nlinarith only [hcoerce, source, remainder, ht, mul_nonneg hτ (sq_nonneg A)]
  exact ⟨hprincipal.1, tangent_appendix_energy_budget_of_terms hW hP₀ hR (Real.sqrt_nonneg _) hMprod hτ
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) rate⟩

private abbrev unitCell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private theorem hasDerivAt_tested_smooth_divergence
    (u w du dw : ℝ × (ℝ × ℝ) → ℝ) (X Y F : ℝ × ℝ → ℝ) {l r t : ℝ} (hl : l < t) (hr : t < r)
    (cu : ContinuousOn u (Icc l r ×ˢ unitCell)) (cw : ContinuousOn w (Icc l r ×ˢ unitCell))
    (cdu : ContinuousOn du (Icc l r ×ˢ unitCell)) (cdw : ContinuousOn dw (Icc l r ×ˢ unitCell))
    (hu : ∀ s ∈ Icc l r, ∀ z ∈ unitCell, HasDerivAt (fun v => u (v,z)) (du (s,z)) s)
    (hw : ∀ s ∈ Icc l r, ∀ z ∈ unitCell, HasDerivAt (fun v => w (v,z)) (dw (s,z)) s)
    (sv : ContDiff ℝ ∞ (fun z => w (t,z) * u (t,z))) (pv : PeriodicXY (fun z => w (t,z) * u (t,z)) 1 1)
    (sX : ContDiff ℝ ∞ X) (sY : ContDiff ℝ ∞ Y) (pX : PeriodicXY X 1 1) (pY : PeriodicXY Y 1 1)
    (cF : Continuous F) (hsource : ∀ z, du (t,z) = F z + (partialX X z + partialY Y z)) :
    let v := fun z => w (t,z) * u (t,z)
    HasDerivAt (fun s => ∫ z, w (s,z) * (u (s,z))^2 ∂ν)
      (2 * (∫ z, v z * F z ∂ν) -
        2 * ((∫ z, partialX v z * X z ∂ν) + ∫ z, partialY v z * Y z ∂ν) +
        ∫ z, dw (t,z) * (u (t,z))^2 ∂ν) t := by
  intro v
  have hν : ν = (volume : Measure (ℝ × ℝ)).restrict unitCell := by
    simp only [ν, unitCell, rectangleMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict unitCell) := by
    rw [← hν]
    dsimp [ν]
    infer_instance
  have hc : IsCompact unitCell := isCompact_Icc.prod isCompact_Icc
  have hm : MeasurableSet unitCell := measurableSet_Icc.prod measurableSet_Icc
  have htd := hasDerivAt_weighted_tangent_energy (volume : Measure (ℝ × ℝ)) hc hm
    u w du dw hl hr cu cw cdu cdw hu hw
  rw [← hν] at htd
  have ht : t ∈ Icc l r := ⟨hl.le, hr.le⟩
  have cslice {G : ℝ × (ℝ × ℝ) → ℝ} (hG : ContinuousOn G (Icc l r ×ˢ unitCell)) :
      ContinuousOn (fun z => G (t,z)) unitCell :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨ht, hz⟩)
  have ivu : Integrable (fun z => v z * du (t,z)) ν := by
    rw [hν]
    exact (sv.continuous.continuousOn.mul (cslice cdu)).integrableOn_compact hc
  have iweight : Integrable (fun z => dw (t,z) * (u (t,z))^2) ν := by
    rw [hν]
    exact ((cslice cdw).mul ((cslice cu).pow 2)).integrableOn_compact hc
  have iF : Integrable (fun z => v z * F z) ν :=
    continuous_rect_integrable 1 1 (fun x y => v (x,y) * F (x,y)) (sv.continuous.mul cF)
  have idiv : Integrable (fun z => v z * (partialX X z + partialY Y z)) ν :=
    continuous_rect_integrable 1 1 (fun x y => v (x,y) * (partialX X (x,y) + partialY Y (x,y)))
      (sv.continuous.mul ((smooth_partialX X sX).continuous.add (smooth_partialY Y sY).continuous))
  have hs : (∫ z, v z * du (t,z) ∂ν) =
      (∫ z, v z * F z ∂ν) + ∫ z, v z * (partialX X z + partialY Y z) ∂ν := by
    have e : (fun z => v z * du (t,z)) =
        fun z => v z * F z + v z * (partialX X z + partialY Y z) := by
      funext z
      rw [hsource z, mul_add]
    rw [e]
    exact integral_add iF idiv
  rw [tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one v X Y sv sX sY pv pX pY] at hs
  change HasDerivAt _ (∫ z, 2 * (v z * du (t,z)) + dw (t,z) * (u (t,z))^2 ∂ν) t at htd
  rw [integral_add (ivu.const_mul 2) iweight, integral_const_mul, hs] at htd
  convert htd using 1
  ring

/-- The order-`k` weighted quadratic energy of the periodic field. -/
noncomputable def tangentAppendixEnergy (k : ℕ) (w u : ℝ × ℝ → ℝ) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k,
    ∫ z, w z * (mixedPartial (a.val.1.val,a.val.2.val) u z)^2 ∂ν

set_option maxHeartbeats 2300000 in
/-- For a smooth time slice of the physical tangent equation, the actual
weighted energy has the rate obtained by summing the mixed derivative
balances. Differentiability in time is required for the displayed mixed
spatial derivatives. -/
theorem hasDerivAt_tangentAppendixEnergyRate (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (k : ℕ) (u : ℝ → smoothPeriodicFunctions 1 1) (f : smoothPeriodicFunctions 1 1)
    (du w dw : ℝ × (ℝ × ℝ) → ℝ) {l r t : ℝ} (hl : l < t) (hr : t < r)
    (cu : ∀ a : PeriodicDerivativeIndex k,
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => mixedPartial (a.val.1.val,a.val.2.val) (u p.1).val p.2)
        (Icc l r ×ˢ unitCell))
    (cdu : ∀ a : PeriodicDerivativeIndex k,
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => mixedPartial (a.val.1.val,a.val.2.val) (fun z => du (p.1,z)) p.2)
        (Icc l r ×ˢ unitCell))
    (cw : ContinuousOn w (Icc l r ×ˢ unitCell)) (cdw : ContinuousOn dw (Icc l r ×ˢ unitCell))
    (hw : ∀ s ∈ Icc l r, ∀ z ∈ unitCell, HasDerivAt (fun v => w (v,z)) (dw (s,z)) s)
    (hu : ∀ (a : PeriodicDerivativeIndex k) s, s ∈ Icc l r → ∀ z ∈ unitCell,
      HasDerivAt (fun v => mixedPartial (a.val.1.val,a.val.2.val) (u v).val z)
        (mixedPartial (a.val.1.val,a.val.2.val) (fun y => du (s,y)) z) s)
    (hwSlice : (fun z => w (t,z)) = tangentInverseFibreDensity d)
    (hsource : (fun z => du (t,z)) = f.val +
      (partialX (tangentPriceCurrent d (u t).val) + partialY (tangentFactorCurrent d (u t).val))) :
    HasDerivAt (fun s => tangentAppendixEnergy k (fun z => w (s,z)) (u s).val)
      (tangentAppendixEnergyRate d k (fun z => dw (t,z)) (u t).val f.val) t := by
  let ν := rectangleMeasure 1 1
  let v := (u t).val
  let X := tangentPriceCurrent d v
  let Y := tangentFactorCurrent d v
  let W := tangentInverseFibreDensity d
  let dwₜ := fun z => dw (t,z)
  let M (a : PeriodicDerivativeIndex k) := mixedPartial (a.val.1.val,a.val.2.val)
  have pv : PeriodicXY v d.Lx d.Ly := by simpa only [hx,hy] using (u t).prop.2
  have reg := tangent_torus_current_regularity d v (u t).prop.1 pv
  have sX : ContDiff ℝ ∞ X := reg.2.2.1.1
  have sY : ContDiff ℝ ∞ Y := reg.2.2.2.1
  have pX : PeriodicXY X 1 1 := by
    have h : PeriodicXY X d.Lx d.Ly := reg.2.2.1.2
    rwa [hx,hy] at h
  have pY : PeriodicXY Y 1 1 := by
    have h : PeriodicXY Y d.Lx d.Ly := reg.2.2.2.2
    rwa [hx,hy] at h
  have sW : ContDiff ℝ ∞ W := reg.2.1.1
  have pW : PeriodicXY W 1 1 := by
    have h : PeriodicXY W d.Lx d.Ly := reg.2.1.2
    rwa [hx,hy] at h
  let G (a : PeriodicDerivativeIndex k) := fun z => W z * M a v z
  let Su (a : PeriodicDerivativeIndex k) := ∫ z, G a z * M a f.val z ∂ν
  let Pe (a : PeriodicDerivativeIndex k) :=
    (∫ z, partialX (G a) z * M a X z ∂ν) + ∫ z, partialY (G a) z * M a Y z ∂ν
  let Ti (a : PeriodicDerivativeIndex k) := ∫ z, dwₜ z * (M a v z)^2 ∂ν
  have step (a : PeriodicDerivativeIndex k) :
      HasDerivAt (fun s => ∫ z, w (s,z) * (M a (u s).val z)^2 ∂ν) (2 * Su a - 2 * Pe a + Ti a) t := by
    let m := a.val.1.val
    let n := a.val.2.val
    have he : M a (fun z => du (t,z)) = M a f.val + (partialX (M a X) + partialY (M a Y)) := by
      have sf : ContDiff ℝ ∞ f.val := f.prop.1
      have sdx : ContDiff ℝ ∞ (partialX X) := smooth_partialX _ sX
      have sdy : ContDiff ℝ ∞ (partialY Y) := smooth_partialY _ sY
      change mixedPartial (m,n) (fun z => du (t,z)) = _
      change (fun z => du (t,z)) = f.val + (partialX X + partialY Y) at hsource
      have sd : ContDiff ℝ ∞ (partialX X + partialY Y) := sdx.add sdy
      rw [hsource, mixedPartial_add_fields _ _ sf sd, mixedPartial_add_fields _ _ sdx sdy,
        mixedPartial_partialX _ sX, mixedPartial_partialY _ sY]
    have sV : ContDiff ℝ ∞ (M a v) := mixedPartial_smooth _ _ (u t).prop.1
    have pV : PeriodicXY (M a v) 1 1 := mixedPartial_periodicXY _ (u t).prop.1 (u t).prop.2 _ _
    have hw' (z : ℝ × ℝ) : w (t,z) = W z := congrFun hwSlice z
    have test_eq : (fun z => w (t,z) * M a v z) = G a := funext fun z => by rw [hw']
    have sG : ContDiff ℝ ∞ (G a) := sW.mul sV
    have pG : PeriodicXY (G a) 1 1 := pW.mul pV
    have htd := hasDerivAt_tested_smooth_divergence (fun p => M a (u p.1).val p.2) w
      (fun p => M a (fun z => du (p.1,z)) p.2) dw (M a X) (M a Y) (M a f.val) hl hr
      (cu a) cw (cdu a) cdw (hu a) hw (test_eq.symm ▸ sG) (test_eq.symm ▸ pG)
      (mixedPartial_smooth _ _ sX) (mixedPartial_smooth _ _ sY)
      (mixedPartial_periodicXY _ sX pX _ _) (mixedPartial_periodicXY _ sY pY _ _)
      (mixedPartial_smooth _ _ f.prop.1).continuous (congrFun he)
    dsimp only at htd
    simp only [hw'] at htd
    exact htd
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => step a
  change HasDerivAt (fun s => tangentAppendixEnergy k (fun z => w (s,z)) (u s).val) _ t at h
  have e : (∑ a, (2 * Su a - 2 * Pe a + Ti a)) = tangentAppendixEnergyRate d k dwₜ v f.val := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum Finset.univ Su 2, ← Finset.mul_sum Finset.univ Pe 2]
    rfl
  rwa [e] at h

/-- The state norm is bounded by the weighted energy when the conditional
density is bounded above by `P`. -/
theorem tangentAppendixStateNorm_sq_le_energy (d : TorusLSVData) (k : ℕ) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (P : ℝ)
    (hπ : ∀ z ∈ unitCell, d.p z / d.q z.1 ≤ P) :
    tangentAppendixStateNorm k u ^ 2 ≤ P * tangentAppendixEnergy k (tangentInverseFibreDensity d) u := by
  let w := tangentInverseFibreDensity d
  let V (a : PeriodicDerivativeIndex k) := mixedPartial (a.val.1.val,a.val.2.val) u
  have cw : Continuous w := (d.smooth_q.continuous.comp continuous_fst).div d.sp.continuous
    fun z => (d.pp z).ne'
  have h : tangentAppendixStateNorm k u ^ 2 = ∑ a, (lpNorm (V a) 2 ν)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [h]
  unfold tangentAppendixEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have cv : Continuous (V a) := (mixedPartial_smooth _ _ su).continuous
  have cv2 : Continuous (fun z => (V a z)^2) := cv.pow 2
  have ht : Continuous (fun z => P * (w z * (V a z)^2)) := continuous_const.mul (cw.mul cv2)
  rw [lpNorm_two_sq_eq _ (rectangle_continuous_memLp_two 1 1 _ cv), ← integral_const_mul]
  apply integral_mono_ae
    (continuous_rect_integrable 1 1 (fun x y => (V a (x,y))^2) cv2)
    (continuous_rect_integrable 1 1 (fun x y => P * (w (x,y) * (V a (x,y))^2)) ht)
  filter_upwards [rectangleMeasure_ae_mem 1 1] with z hz
  have e : 1 ≤ P * w z := by
    change 1 ≤ P * (d.q z.1 / d.p z)
    rw [← mul_div_assoc, le_div_iff₀ (d.pp z), one_mul]
    exact (div_le_iff₀ (d.q_pos z.1)).mp (hπ z hz)
  change (V a z)^2 ≤ P * (w z * (V a z)^2)
  rw [← mul_assoc]
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))

/-- The exact zero state has zero weighted energy. -/
theorem tangentAppendixEnergy_zero (k : ℕ) (w : ℝ × ℝ → ℝ) : tangentAppendixEnergy k w 0 = 0 := by
  have zero_diff (m n : ℕ) : mixedPartial (m,n) (0 : ℝ × ℝ → ℝ) = 0 := by
    let Z := mixedPartial (m,n) (0 : ℝ × ℝ → ℝ)
    have h : Z = Z + Z := by
      simpa only [zero_add] using mixedPartial_add_fields (0 : ℝ × ℝ → ℝ) 0 contDiff_const contDiff_const m n
    exact (add_left_cancel ((add_zero Z).trans h)).symm
  simp [tangentAppendixEnergy, zero_diff]

/-- The quantitative Appendix A bounds for a smooth zero-trace path with a
uniform differential energy estimate. The energy comparison uses the
actual inverse conditional density on each time slice. -/
theorem tangentAppendix_energy_bounds_on_path {T K g₀ P : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hg : 0 < g₀) (hP : 0 < P) (k : ℕ) (d : ℝ → TorusLSVData) (u : ℝ → smoothPeriodicFunctions 1 1)
    (F : ℝ → ℝ) (hzero : (u 0).val = 0)
    (hπ : ∀ t ∈ Icc 0 T, ∀ z ∈ unitCell, (d t).p z / (d t).q z.1 ≤ P)
    (cE : ContinuousOn (fun t => tangentAppendixEnergy k (tangentInverseFibreDensity (d t)) (u t).val) (Icc 0 T))
    (cD : ContinuousOn (fun t => tangentAppendixGradientNorm k (u t).val) (Icc 0 T))
    (cF : ContinuousOn F (Icc 0 T))
    (hbal : ∀ t ∈ Ioo 0 T, ∃ e,
      HasDerivAt (fun t => tangentAppendixEnergy k (tangentInverseFibreDensity (d t)) (u t).val) e t ∧
      let A := tangentAppendixStateNorm k (u t).val
      let D := tangentAppendixGradientNorm k (u t).val
      e / 2 + g₀ * D^2 ≤ K * (A^2 + A * D + (A + D) * F t)) :
    let L := 4 * (K + K^2 / g₀ + 1)
    let S := L * Real.exp (L * P * T)
    (∀ t ∈ Icc 0 T, tangentAppendixStateNorm k (u t).val ^ 2 ≤ P * S * (∫ r in (0 : ℝ)..T, F r ^ 2)) ∧
      (∫ t in (0 : ℝ)..T, tangentAppendixGradientNorm k (u t).val ^ 2) ≤
        L * (1 + T * P * S) * (∫ t in (0 : ℝ)..T, F t ^ 2) / g₀ := by
  let E := fun t => tangentAppendixEnergy k (tangentInverseFibreDensity (d t)) (u t).val
  let A := fun t => tangentAppendixStateNorm k (u t).val
  let D := fun t => tangentAppendixGradientNorm k (u t).val
  have hE₀ : E 0 = 0 := by dsimp only [E]; rw [hzero, tangentAppendixEnergy_zero]
  exact Analysis.dissipative_energy_bounds_of_budget hT hK hg hP E A D F cE cD cF hE₀
    (fun t ht => tangentAppendixStateNorm_sq_le_energy (d t) k (u t).val (u t).prop.1 P (hπ t ht)) hbal

end DufetelleMath.MathematicalFinance
