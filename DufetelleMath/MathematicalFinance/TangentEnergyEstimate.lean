/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentTorusCurrents
import DufetelleMath.MathematicalFinance.TangentTorusPrincipal
import DufetelleMath.MathematicalFinance.TangentWeightedBalance
import DufetelleMath.MathematicalFinance.TangentCurrentError

/-! The quantitative weighted energy estimate for the nonlocal tangent. -/

open MeasureTheory Set LSV
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

/-- Subtracting the principal weighted-gradient pairing leaves an error
of order `‖u‖₂² + ‖u‖₂ ‖∇u‖₂`. The bound includes both currents and both
derivatives of the weight. -/
theorem tangent_tested_currents_error_bound (u g X Y PX PY RX RY : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (sg : ContDiff ℝ ∞ g)
    (cX : Continuous X) (cY : Continuous Y) (cRX : Continuous RX) (cRY : Continuous RY)
    (eX : X = PX + RX) (eY : Y = PY + RY) (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hg : ∀ᵐ z ∂rectangleMeasure 1 1, |g z| ≤ B)
    (hgx : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX g z| ≤ B)
    (hgy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY g z| ≤ B)
    (h : let ν := rectangleMeasure 1 1
      let U := lpNorm u 2 ν
      let G := Real.sqrt ((lpNorm (partialX u) 2 ν)^2 + (lpNorm (partialY u) 2 ν)^2)
      lpNorm RX 2 ν ≤ K * U ∧ lpNorm RY 2 ν ≤ K * U ∧
        lpNorm X 2 ν ≤ K * (U + G) ∧ lpNorm Y 2 ν ≤ K * (U + G)) :
    let ν := rectangleMeasure 1 1
    let U := lpNorm u 2 ν
    let G := Real.sqrt ((lpNorm (partialX u) 2 ν)^2 + (lpNorm (partialY u) 2 ν)^2)
    let T := (∫ z, partialX (fun w => g w * u w) z * X z ∂ν) +
      (∫ z, partialY (fun w => g w * u w) z * Y z ∂ν)
    let P := ∫ z, g z * partialX u z * PX z + g z * partialY u z * PY z ∂ν
    |T - P| ≤ (4 * B * K) * (U^2 + U * G) := by
  intro ν U G T P
  have intc (F : ℝ × ℝ → ℝ) (cF : Continuous F) : Integrable F ν :=
    continuous_rect_integrable 1 1 (fun x y => F (x,y)) cF
  have cx := (smooth_partialX u su).continuous
  have cy := (smooth_partialY u su).continuous
  have cPx : Continuous PX := by
    have hP : PX = X - RX := by rw [eX, add_sub_cancel_right]
    rw [hP]
    exact cX.sub cRX
  have cPy : Continuous PY := by
    have hP : PY = Y - RY := by rw [eY, add_sub_cancel_right]
    rw [hP]
    exact cY.sub cRY
  let tx := ∫ z, partialX (fun w => g w * u w) z * X z ∂ν
  let ty := ∫ z, partialY (fun w => g w * u w) z * Y z ∂ν
  let px := ∫ z, g z * partialX u z * PX z ∂ν
  let py := ∫ z, g z * partialY u z * PY z ∂ν
  have itx := intc (fun z => partialX (fun w => g w * u w) z * X z)
    ((smooth_partialX _ (sg.mul su)).continuous.mul cX)
  have ity := intc (fun z => partialY (fun w => g w * u w) z * Y z)
    ((smooth_partialY _ (sg.mul su)).continuous.mul cY)
  have ipx := intc (fun z => g z * partialX u z * PX z) ((sg.continuous.mul cx).mul cPx)
  have ipy := intc (fun z => g z * partialY u z * PY z) ((sg.continuous.mul cy).mul cPy)
  have hx : |tx - px| ≤ B * (U * lpNorm X 2 ν + lpNorm (partialX u) 2 ν * lpNorm RX 2 ν) := by
    dsimp only [tx, px]
    rw [← integral_sub itx ipx, partialX_smooth_mul g u sg su]
    exact tangent_test_current_error_le u (partialX u) g (partialX g) X PX RX B hB
      (fun z => congrFun eX z) hg hgx
      (rectangle_continuous_memLp_two 1 1 _ su.continuous)
      (rectangle_continuous_memLp_two 1 1 _ cx)
      (rectangle_continuous_memLp_two 1 1 _ cX)
      (rectangle_continuous_memLp_two 1 1 _ cRX)
      (intc _ (((smooth_partialX g sg).continuous.mul su.continuous).mul cX))
      (intc _ ((sg.continuous.mul cx).mul cRX))
  have hy : |ty - py| ≤ B * (U * lpNorm Y 2 ν + lpNorm (partialY u) 2 ν * lpNorm RY 2 ν) := by
    dsimp only [ty, py]
    rw [← integral_sub ity ipy, partialY_smooth_mul g u sg su]
    exact tangent_test_current_error_le u (partialY u) g (partialY g) Y PY RY B hB
      (fun z => congrFun eY z) hg hgy
      (rectangle_continuous_memLp_two 1 1 _ su.continuous)
      (rectangle_continuous_memLp_two 1 1 _ cy)
      (rectangle_continuous_memLp_two 1 1 _ cY)
      (rectangle_continuous_memLp_two 1 1 _ cRY)
      (intc _ (((smooth_partialY g sg).continuous.mul su.continuous).mul cY))
      (intc _ ((sg.continuous.mul cy).mul cRY))
  have hU : 0 ≤ U := lpNorm_nonneg
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hxG : lpNorm (partialX u) 2 ν ≤ G :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hyG : lpNorm (partialY u) 2 ν ≤ G :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨hRX, hRY, hX, hY⟩ := h
  have hx' := hx.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hX hU) (mul_le_mul hxG hRX lpNorm_nonneg hG)) hB)
  have hy' := hy.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hY hU) (mul_le_mul hyG hRY lpNorm_nonneg hG)) hB)
  have he : T - P = (tx - px) + (ty - py) := by
    dsimp only [T, P]
    rw [integral_add ipx ipy]
    change tx + ty - (px + py) = _
    ring
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add hx' hy').trans ?_)
  nlinarith only [mul_nonneg (mul_nonneg hB hK) (sq_nonneg U)]

/-- The nonlocal mean in the price current agrees with the normalized
principal form when the perturbation has zero price marginal. -/
theorem tangent_principal_price_as_weighted (d : TorusLSVData) (hy : d.Ly = 1)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (hzero : marginal 1 u = 0) (z : ℝ × ℝ) :
    tangentPrincipalPriceCurrent d u z =
      d.aw z / 2 * (partialX u z - (d.p z / d.q z.1) *
        marginal 1 (fun w => d.w w * partialX u w) z.1) +
        tangentMixedMultiplier d z * partialY u z := by
  let k := tangentMomentKernel d.Ly d.p d.V
  let x := z.1
  let q := d.q x
  let v := fun y => partialX u (x,y)
  let m := fun y => d.w (x,y)
  have cq : q ≠ 0 := (d.q_pos x).ne'
  have cv : Continuous v := (smooth_partialX u su).continuous.comp
    (continuous_const.prodMk continuous_id)
  have cm : Continuous m := d.smooth_w.continuous.comp (continuous_const.prodMk continuous_id)
  have hzero' := congrFun (tangent_zero_marginal_partialX 1 u (su.of_le (by simp)) hzero) x
  change (∫ y in Icc (0 : ℝ) 1, v y) = (0 : ℝ) at hzero'
  have h (y : ℝ) : k (x,y) * v y = (m y * v y - v y) / q := by
    change (m y - 1) / q * v y = _
    ring
  have he : marginal d.Ly (fun w => k w * partialX u w) x =
      marginal 1 (fun w => d.w w * partialX u w) x / q := by
    unfold marginal
    rw [hy]
    change (∫ y in Icc (0 : ℝ) 1, k (x,y) * v y) = (∫ y in Icc (0 : ℝ) 1, m y * v y) / q
    have im : IntegrableOn (fun y => m y * v y) (Icc (0 : ℝ) 1) volume :=
      (cm.mul cv).integrableOn_Icc
    have iv : IntegrableOn v (Icc (0 : ℝ) 1) volume := cv.integrableOn_Icc
    simp_rw [h]
    rw [integral_div, integral_sub im iv, hzero', sub_zero]
  change d.aw z / 2 * (partialX u z - d.p z *
      marginal d.Ly (fun w => k w * partialX u w) x) + tangentMixedMultiplier d z * partialY u z =
    d.aw z / 2 * (partialX u z - d.p z / q *
      marginal 1 (fun w => d.w w * partialX u w) x) + tangentMixedMultiplier d z * partialY u z
  rw [he]
  ring

/-- The spatially tested residual of the tangent equation on the unit torus. -/
def HasTangentSpatialResidual (d : TorusLSVData) (u du : ℝ × ℝ → ℝ)
    (f : periodicSobolevHminusOne 1 1) : Prop :=
  ∀ (v : ℝ × ℝ → ℝ) (sv : ContDiff ℝ ∞ v) (pv : PeriodicXY v 1 1),
    f (smoothPeriodicSobolevTest v sv pv) =
      ∫ z, v z * (du z - (partialX (tangentPriceCurrent d u) z +
        partialY (tangentFactorCurrent d u) z)) ∂rectangleMeasure 1 1

/-- At a regular time, the smooth calibrated tangent satisfies the energy
inequality of the physical unit torus. All constants are supplied by
coefficient bounds, so this estimate can be used uniformly in time. -/
theorem hasDerivAt_tangent_energy_estimate (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1)
    (u g du dg : ℝ × (ℝ × ℝ) → ℝ) {l r t : ℝ} (hl : l < t) (hr : t < r)
    (cu : ContinuousOn u (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cg : ContinuousOn g (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cdu : ContinuousOn du (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cdg : ContinuousOn dg (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hu : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 1 ×ˢ Icc 0 1,
      HasDerivAt (fun v => u (v,z)) (du (s,z)) s)
    (hg : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 1 ×ˢ Icc 0 1,
      HasDerivAt (fun v => g (v,z)) (dg (s,z)) s)
    (hgt : (fun z => g (t,z)) = tangentInverseFibreDensity d)
    (su : ContDiff ℝ ∞ (fun z => u (t,z)))
    (pu : PeriodicXY (fun z => u (t,z)) 1 1)
    (hu₀ : marginal 1 (fun z => u (t,z)) = 0)
    (ρmax a₀ m₀ η₀ P M B W H : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ z, |d.rho z| ≤ ρmax) (ha₀ : 0 < a₀) (hm₀ : 0 < m₀)
    (hη₀ : 0 < η₀) (hP : 0 < P) (hW₀ : 0 ≤ W)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ d.a x)
    (hη : ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ d.eta y)
    (hm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ d.w z)
    (hπ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d.p z / d.q z.1 ≤ P)
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |partialY (tangentMixedMultiplier d) z| ≤ M)
    (hcoeff : TangentCurrentCoefficientBound d B)
    (hW : ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity d z| ≤ W)
    (hWx : ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity d) z| ≤ W)
    (hWy : ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity d) z| ≤ W)
    (hH : ∀ᵐ z ∂rectangleMeasure 1 1, |dg (t,z)| ≤ H)
    (f : periodicSobolevHminusOne 1 1)
    (hsource : HasTangentSpatialResidual d (fun z => u (t,z)) (fun z => du (t,z)) f) :
    let ν := rectangleMeasure 1 1
    let U := lpNorm (fun z => u (t,z)) 2 ν
    let G := Real.sqrt ((lpNorm (partialX (fun z => u (t,z))) 2 ν)^2 +
      (lpNorm (partialY (fun z => u (t,z))) 2 ν)^2)
    let α := 1 - ρmax
    let γ := min (α * a₀ / 4 * (m₀ / (P * m₀⁻¹))) (α / 2 * (η₀^2 / P))
    let C₀ := m₀⁻¹ * M^2 / (α * a₀)
    let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
      Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
    let C₁ := 4 * W * K
    let C₂ := 2 * W
    0 < γ ∧ ∃ e : ℝ, HasDerivAt (fun s => ∫ z, g (s,z) * (u (s,z))^2 ∂ν) e t ∧
      e + γ * G^2 ≤
        (H + 2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂) * U^2 +
          (C₂ + 2 * C₂^2 / γ) * ‖f‖^2 := by
  intro ν U G α γ C₀ K C₁ C₂
  let v := fun z => u (t,z)
  let w := fun z => g (t,z)
  let X := tangentPriceCurrent d v
  let Y := tangentFactorCurrent d v
  let PX := tangentPrincipalPriceCurrent d v
  let PY := tangentPrincipalFactorCurrent d v
  have reg := tangent_torus_current_regularity d v su (by rwa [hx, hy])
  have hgw : w = tangentInverseFibreDensity d := hgt
  have sw : ContDiff ℝ ∞ w := by
    rw [hgw]
    exact reg.2.1.1
  have pw : PeriodicXY w 1 1 := by
    rw [hgw]
    exact (congrArg₂ (PeriodicXY (tangentInverseFibreDensity d)) hx hy).mp reg.2.1.2
  have sX : ContDiff ℝ ∞ X := reg.2.2.1.1
  have sY : ContDiff ℝ ∞ Y := reg.2.2.2.1
  have pX : PeriodicXY X 1 1 := (congrArg₂ (PeriodicXY X) hx hy).mp reg.2.2.1.2
  have pY : PeriodicXY Y 1 1 := (congrArg₂ (PeriodicXY Y) hx hy).mp reg.2.2.2.2
  let S := f (smoothPeriodicSobolevTest (fun z => w z * v z) (sw.mul su) (pw.mul pu))
  let T := (∫ z, partialX (fun z => w z * v z) z * X z ∂ν) +
    ∫ z, partialY (fun z => w z * v z) z * Y z ∂ν
  let Q := ∫ z, w z * partialX v z * PX z + w z * partialY v z * PY z ∂ν
  let V := ∫ z, dg (t,z) * (v z)^2 ∂ν
  have hbalance : HasDerivAt (fun s => ∫ z, g (s,z) * (u (s,z))^2 ∂ν)
      (2 * S - 2 * T + V) t :=
    hasDerivAt_tangent_weighted_balance 1 1 zero_lt_one zero_lt_one
      u g du dg X Y hl hr cu cg cdu cdg hu hg sw su pw pu sX sY pX pY f hsource
  have hU : U^2 = ∫ z, (v z)^2 ∂ν :=
    lpNorm_two_sq_eq v (rectangle_continuous_memLp_two 1 1 v su.continuous)
  have hG : G^2 = (∫ z, (partialX v z)^2 ∂ν) + ∫ z, (partialY v z)^2 ∂ν := by
    dsimp only [G]
    rw [Real.sq_sqrt (by positivity),
      lpNorm_two_sq_eq _ (rectangle_continuous_memLp_two 1 1 _ (smooth_partialX v su).continuous),
      lpNorm_two_sq_eq _ (rectangle_continuous_memLp_two 1 1 _ (smooth_partialY v su).continuous)]
  have hw (z : ℝ × ℝ) : w z = (d.p z / d.q z.1)⁻¹ := by
    change g (t,z) = _
    rw [congrFun hgt z, inv_div]
    rfl
  have hp := tangent_physical_principal_torus d hy ρmax a₀ m₀ η₀ P M hρmax hρ ha₀ hm₀ hη₀ hP
    ha hη hm hπ hM v su pu hu₀
  have hγ : 0 < γ := hp.1
  have hprincipal : γ * G^2 ≤ Q + C₀ * U^2 := by
    rw [hG, hU]
    refine hp.2.2.trans_eq ?_
    congr 1
    apply integral_congr_ae (ae_of_all _ ?_)
    intro z
    dsimp only [PX, PY]
    rw [tangent_principal_price_as_weighted d hy v su hu₀ z, hw]
    rfl
  have hK : 0 ≤ K := add_nonneg
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcoeff.nonneg
  obtain ⟨rx,ry,cRx,cRy,eX,eY,hRx,hRy,hX,hY⟩ :=
    tangent_torus_current_norms d hx hy v su pu B hcoeff
  have herr : |T - Q| ≤ C₁ * (U^2 + U * G) := by
    apply tangent_tested_currents_error_bound v w X Y PX PY rx ry su sw sX.continuous sY.continuous
      cRx cRy eX eY W K hW₀ hK
    · simpa only [hgw] using hW
    · simpa only [hgw] using hWx
    · simpa only [hgw] using hWy
    · exact ⟨hRx,hRy,hX,hY⟩
  have hs : S ≤ C₂ * ‖f‖ * (U + G) := by
    apply (le_abs_self S).trans
    apply tangent_dual_source_le_spatial_norm w v sw su pw pu W hW₀
    · simpa only [hgw, Real.norm_eq_abs] using hW
    · simpa only [hgw, Real.norm_eq_abs] using hWx
    · simpa only [hgw, Real.norm_eq_abs] using hWy
  have hweight : V ≤ H * U^2 := by
    rw [hU, ← integral_const_mul]
    have i : Integrable (fun z => v z ^ 2) ν :=
      continuous_rect_integrable 1 1 (fun x y => v (x,y)^2) (su.continuous.pow 2)
    have iV : Integrable (fun z => dg (t,z) * (v z)^2) ν := by
      let R := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      have cwt : ContinuousOn (fun z => dg (t,z)) R :=
        cdg.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun z hz => ⟨⟨hl.le, hr.le⟩, hz⟩)
      change Integrable (fun z => dg (t,z) * (v z)^2) (rectangleMeasure 1 1)
      rw [rectangleMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (cwt.mul (su.continuous.continuousOn.pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    apply integral_mono_ae iV (i.const_mul H)
    filter_upwards [hH] with z hz
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hz) (sq_nonneg _)
  have hR : -C₁ * (U^2 + U * G) ≤ T - Q := by
    rw [neg_mul]
    exact (abs_le.mp herr).1
  refine ⟨hγ, 2 * S - 2 * T + V, hbalance, ?_⟩
  apply tangent_energy_of_test_balance hγ (by dsimp only [C₂]; positivity) hprincipal
    hR hs hweight
  ring

/-- A common set of reference bounds yields a single energy estimate on
the entire cylinder. The full-current bounds come from compactness and
the prior explicit coefficient estimates. -/
theorem tangent_energy_on_cylinder (d : ℝ → TorusLSVData)
    (u g du dg : ℝ × (ℝ × ℝ) → ℝ) (l r : ℝ)
    (hx : ∀ t ∈ Ioo l r, (d t).Lx = 1) (hy : ∀ t ∈ Ioo l r, (d t).Ly = 1)
    (cu : ContinuousOn u (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cg : ContinuousOn g (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cdu : ContinuousOn du (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cdg : ContinuousOn dg (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hu : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 1 ×ˢ Icc 0 1,
      HasDerivAt (fun v => u (v,z)) (du (s,z)) s)
    (hg : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 1 ×ˢ Icc 0 1,
      HasDerivAt (fun v => g (v,z)) (dg (s,z)) s)
    (hgt : ∀ t ∈ Ioo l r, (fun z => g (t,z)) = tangentInverseFibreDensity (d t))
    (su : ∀ t ∈ Ioo l r, ContDiff ℝ ∞ (fun z => u (t,z)))
    (pu : ∀ t ∈ Ioo l r, PeriodicXY (fun z => u (t,z)) 1 1)
    (hu₀ : ∀ t ∈ Ioo l r, marginal 1 (fun z => u (t,z)) = 0)
    (ρmax a₀ m₀ η₀ P M W H : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ t ∈ Ioo l r, ∀ z, |(d t).rho z| ≤ ρmax)
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hP : 0 < P) (hW₀ : 0 ≤ W)
    (ha : ∀ t ∈ Ioo l r, ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ (d t).a x)
    (hη : ∀ t ∈ Ioo l r, ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ (d t).eta y)
    (hm : ∀ t ∈ Ioo l r, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ (d t).w z)
    (hπ : ∀ t ∈ Ioo l r, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (d t).p z / (d t).q z.1 ≤ P)
    (hM : ∀ t ∈ Ioo l r, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |partialY (tangentMixedMultiplier (d t)) z| ≤ M)
    (hcoeff : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => tangentCurrentCoefficientVector (d w.1) w.2)
      (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hW : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity (d t) z| ≤ W)
    (hWx : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1,
      |partialX (tangentInverseFibreDensity (d t)) z| ≤ W)
    (hWy : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1,
      |partialY (tangentInverseFibreDensity (d t)) z| ≤ W)
    (hH : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1, |dg (t,z)| ≤ H)
    (f : ℝ → periodicSobolevHminusOne 1 1)
    (hsource : ∀ t ∈ Ioo l r,
      HasTangentSpatialResidual (d t) (fun z => u (t,z)) (fun z => du (t,z)) (f t)) :
    let ν := rectangleMeasure 1 1
    ∃ γ K : ℝ, 0 < γ ∧ 0 ≤ K ∧ ∀ t ∈ Ioo l r,
      ∃ e : ℝ, HasDerivAt (fun s => ∫ z, g (s,z) * (u (s,z))^2 ∂ν) e t ∧
        e + γ * ((lpNorm (partialX (fun z => u (t,z))) 2 ν)^2 +
          (lpNorm (partialY (fun z => u (t,z))) 2 ν)^2) ≤
          K * ((lpNorm (fun z => u (t,z)) 2 ν)^2 + ‖f t‖^2) := by
  intro ν
  obtain ⟨B,_,hcoef⟩ := exists_tangent_current_coefficient_bound_on_cylinder d l r hcoeff
  let α := 1 - ρmax
  let γ := min (α * a₀ / 4 * (m₀ / (P * m₀⁻¹))) (α / 2 * (η₀^2 / P))
  let C₀ := m₀⁻¹ * M^2 / (α * a₀)
  let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
    Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
  let C₁ := 4 * W * K
  let C₂ := 2 * W
  let A := H + 2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂
  let F := C₂ + 2 * C₂^2 / γ
  let CK := max 0 (max A F)
  have hα : 0 < α := sub_pos.mpr hρmax
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  refine ⟨γ, CK, hγ, le_max_left _ _, ?_⟩
  intro t ht
  have hp := hasDerivAt_tangent_energy_estimate (d t) (hx t ht) (hy t ht)
    u g du dg ht.1 ht.2 cu cg cdu cdg hu hg (hgt t ht) (su t ht) (pu t ht) (hu₀ t ht)
    ρmax a₀ m₀ η₀ P M B W H hρmax (hρ t ht) ha₀ hm₀ hη₀ hP hW₀
    (ha t ht) (hη t ht) (hm t ht) (hπ t ht) (hM t ht) (hcoef t ⟨ht.1.le, ht.2.le⟩)
    (hW t ht) (hWx t ht) (hWy t ht) (hH t ht) (f t) (hsource t ht)
  obtain ⟨e, he, hb⟩ := hp.2
  rw [Real.sq_sqrt (by positivity)] at hb
  refine ⟨e, he, hb.trans ?_⟩
  let U := lpNorm (fun z => u (t,z)) 2 ν
  change A * U^2 + F * ‖f t‖^2 ≤ CK * (U^2 + ‖f t‖^2)
  rw [mul_add CK]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((le_max_left A F).trans (le_max_right 0 _)) (sq_nonneg U))
    (mul_le_mul_of_nonneg_right ((le_max_right A F).trans (le_max_right 0 _)) (sq_nonneg ‖f t‖))

end DufetelleMath.MathematicalFinance
