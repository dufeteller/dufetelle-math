/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixPrincipal
import DufetelleMath.MathematicalFinance.TangentPhysicalFluxRemainders
import DufetelleMath.MathematicalFinance.TangentPrincipalFluxBudget

/-! Weighted test errors for the mixed physical currents on the unit torus. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev ν := rectangleMeasure 1 1
private noncomputable abbrev ν' := (cellMeasure 1).prod (cellMeasure 1)

private theorem unitMeasure_eq : ν = ν' := by simp [ν, ν', rectangleMeasure, cellMeasure]

/-- The norm of a periodic L² class is the physical norm of its almost-everywhere representative. -/
theorem norm_periodicRectangleL2_eq_lpNorm_of_ae {f : ℝ × ℝ → ℝ} {a : PeriodicRectangleL2 1 1}
    (ha : a =ᵐ[ν'] f) : ‖a‖ = lpNorm f 2 ν := by
  rw [unitMeasure_eq, Lp.norm_def, lpNorm, eLpNorm_congr_ae ha]

/-- The maximum norm of the smooth jet is bounded by the quadratic
state norm used in Appendix A. -/
theorem norm_smoothPeriodicHigherSobolevLinearMap_le_tangentAppendixStateNorm (k : ℕ)
    (u : smoothPeriodicFunctions 1 1) :
    ‖smoothPeriodicHigherSobolevLinearMap 1 1 k u‖ ≤ tangentAppendixStateNorm k u.val := by
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 k u
  change ‖j.val‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => ?_
  let U (a : PeriodicDerivativeIndex k) := lpNorm (mixedPartial (a.val.1.val,a.val.2.val) u.val) 2 ν
  have h : ‖j.val a‖ = U a := norm_periodicRectangleL2_eq_lpNorm_of_ae (smoothPeriodicHigherSobolevJet_coe 1 1 k u a)
  rw [h]
  change U a ≤ Real.sqrt (∑ b, U b ^ 2)
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun b => U b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ _)

/-- The principal flux operator bound controls both scalar current norms
on the smooth zero-marginal core. -/
theorem lpNorm_tangentPrincipalCurrents_le (d : TorusLSVData) (hy : d.Ly = 1)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1) (hz : marginal 1 u = 0) :
    let G := Real.sqrt ((lpNorm (partialX u) 2 ν)^2 + (lpNorm (partialY u) 2 ν)^2)
    let P₀ := periodicPhysicalPrincipalFluxBound d
    lpNorm (tangentPrincipalPriceCurrent d u) 2 ν ≤ P₀ * G ∧
      lpNorm (tangentPrincipalFactorCurrent d u) 2 ν ≤ P₀ * G := by
  intro G P₀
  let J := smoothPeriodicSobolevTest u su pu
  let v := (J.val.2.1, J.val.2.2)
  let L := periodicPhysicalPrincipalFlux d
  let F := L v
  have aeX : J.val.2.1 =ᵐ[ν'] partialX u :=
    (continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ su).continuous).coeFn_toLp
  have aeY : J.val.2.2 =ᵐ[ν'] partialY u :=
    (continuous_memLp_periodicRectangle 1 1 (smooth_partialY _ su).continuous).coeFn_toLp
  have ae := periodicPhysicalPrincipalFlux_on_smooth_zero_marginal d hy u su pu hz
  have hG : ‖v‖ ≤ G := by
    change max ‖J.val.2.1‖ ‖J.val.2.2‖ ≤ G
    rw [norm_periodicRectangleL2_eq_lpNorm_of_ae aeX, norm_periodicRectangleL2_eq_lpNorm_of_ae aeY]
    exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have hP : ‖L‖ ≤ P₀ := norm_periodicPhysicalPrincipalFlux_le d
  have hF : ‖F‖ ≤ P₀ * G := (L.le_opNorm v).trans
    (mul_le_mul hP hG (norm_nonneg _) ((norm_nonneg L).trans hP))
  exact ⟨le_of_eq (norm_periodicRectangleL2_eq_lpNorm_of_ae ae.1).symm |>.trans ((norm_fst_le F).trans hF),
    le_of_eq (norm_periodicRectangleL2_eq_lpNorm_of_ae ae.2).symm |>.trans ((norm_snd_le F).trans hF)⟩

/-- The spatial error when the two differentiated fluxes are tested
against the weighted perturbation. -/
noncomputable def tangentAppendixTestFluxError (w v X Y PX PY : ℝ × ℝ → ℝ) : ℝ :=
  (∫ z, partialX (fun s => w s * v s) z * X z - (w z * partialX v z) * PX z ∂ν) +
    ∫ z, partialY (fun s => w s * v s) z * Y z - (w z * partialY v z) * PY z ∂ν

set_option maxHeartbeats 1300000 in
/-- The weighted test error for a single derivative. Both full currents
contribute to the multiplier of the principal bound `P`, and their
remainders enter through their sum of `L²` norms. -/
theorem abs_tangentAppendixTestFluxError_le (w v X Y PX PY : ℝ × ℝ → ℝ)
    (sw : ContDiff ℝ ∞ w) (sv : ContDiff ℝ ∞ v) (cX : Continuous X) (cY : Continuous Y)
    (cPX : Continuous PX) (cPY : Continuous PY) (W P : ℝ) (hW : 0 ≤ W)
    (hw : ∀ᵐ z ∂ν, |w z| ≤ W) (hwx : ∀ᵐ z ∂ν, |partialX w z| ≤ W) (hwy : ∀ᵐ z ∂ν, |partialY w z| ≤ W)
    (hPX : lpNorm PX 2 ν ≤ P * Real.sqrt ((lpNorm (partialX v) 2 ν)^2 + (lpNorm (partialY v) 2 ν)^2))
    (hPY : lpNorm PY 2 ν ≤ P * Real.sqrt ((lpNorm (partialX v) 2 ν)^2 + (lpNorm (partialY v) 2 ν)^2)) :
    let A := lpNorm v 2 ν
    let D := Real.sqrt ((lpNorm (partialX v) 2 ν)^2 + (lpNorm (partialY v) 2 ν)^2)
    let R := lpNorm (X - PX) 2 ν + lpNorm (Y - PY) 2 ν
    |tangentAppendixTestFluxError w v X Y PX PY| ≤ W * (A * (2 * P * D + R) + D * R) := by
  intro A D R
  let RX := X - PX
  let RY := Y - PY
  have cRX : Continuous RX := cX.sub cPX
  have cRY : Continuous RY := cY.sub cPY
  have cx := (smooth_partialX v sv).continuous
  have cy := (smooth_partialY v sv).continuous
  have intc (V : ℝ × ℝ → ℝ) (cV : Continuous V) : Integrable V ν :=
    continuous_rect_integrable 1 1 (fun x y => V (x,y)) cV
  have mem (V : ℝ × ℝ → ℝ) (cV : Continuous V) : MemLp V 2 ν :=
    rectangle_continuous_memLp_two 1 1 V cV
  have ex (z : ℝ × ℝ) : X z = PX z + RX z := by dsimp [RX]; ring
  have ey (z : ℝ × ℝ) : Y z = PY z + RY z := by dsimp [RY]; ring
  have tx := tangent_test_current_error_le v (partialX v) w (partialX w) X PX RX W hW ex hw hwx
    (mem v sv.continuous) (mem _ cx) (mem X cX) (mem RX cRX)
    (intc _ (((smooth_partialX _ sw).continuous.mul sv.continuous).mul cX))
    (intc _ ((sw.continuous.mul cx).mul cRX))
  have ty := tangent_test_current_error_le v (partialY v) w (partialY w) Y PY RY W hW ey hw hwy
    (mem v sv.continuous) (mem _ cy) (mem Y cY) (mem RY cRY)
    (intc _ (((smooth_partialY _ sw).continuous.mul sv.continuous).mul cY))
    (intc _ ((sw.continuous.mul cy).mul cRY))
  have hxD : lpNorm (partialX v) 2 ν ≤ D := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hyD : lpNorm (partialY v) 2 ν ≤ D := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hA : 0 ≤ A := lpNorm_nonneg
  have hX : lpNorm X 2 ν ≤ P * D + lpNorm RX 2 ν := by
    rw [show X = PX + RX from funext ex]
    exact (lpNorm_add_le (mem PX cPX) (by norm_num)).trans (add_le_add hPX le_rfl)
  have hY : lpNorm Y 2 ν ≤ P * D + lpNorm RY 2 ν := by
    rw [show Y = PY + RY from funext ey]
    exact (lpNorm_add_le (mem PY cPY) (by norm_num)).trans (add_le_add hPY le_rfl)
  rw [tangentAppendixTestFluxError, partialX_smooth_mul w v sw sv, partialY_smooth_mul w v sw sv]
  refine (abs_add_le ..).trans ((add_le_add tx ty).trans ?_)
  calc
    _ ≤ W * (A * (P * D + lpNorm RX 2 ν) + D * lpNorm RX 2 ν) +
        W * (A * (P * D + lpNorm RY 2 ν) + D * lpNorm RY 2 ν) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hX hA)
        (mul_le_mul_of_nonneg_right hxD lpNorm_nonneg)) hW)
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hY hA)
          (mul_le_mul_of_nonneg_right hyD lpNorm_nonneg)) hW)
    _ = _ := by
      change _ = W * (A * (2 * P * D + (lpNorm RX 2 ν + lpNorm RY 2 ν)) + D * (lpNorm RX 2 ν + lpNorm RY 2 ν))
      ring

private theorem tangent_sum_test_errors_le {ι : Type*} [Fintype ι]
    (a d r e : ι → ℝ) (W P R : ℝ) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, |e i| ≤ W * (a i * (2 * P * d i + r i) + d i * r i))
    (hs : (∑ i, r i) ≤ R * Real.sqrt (∑ i, a i ^ 2)) :
    let A := Real.sqrt (∑ i, a i ^ 2)
    let D := Real.sqrt (∑ i, d i ^ 2)
    |∑ i, e i| ≤ W * A * (2 * P * D + R * A) + W * R * A * D := by
  intro A D
  have ha (i : ι) : a i ≤ A := Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ _))
  have hd (i : ι) : d i ≤ D := Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ _))
  have had : (∑ i, a i * d i) ≤ A * D := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a d
  have hrd : (∑ i, (a i + d i) * r i) ≤ (A + D) * (R * A) := by
    calc
      _ ≤ ∑ i, (A + D) * r i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (add_le_add (ha i) (hd i)) (hr i)
      _ = (A + D) * (∑ i, r i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ i, |e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, W * ((2 * P) * (a i * d i) + (a i + d i) * r i) := Finset.sum_le_sum fun i _ =>
      (he i).trans_eq (by ring)
    _ = W * ((2 * P) * (∑ i, a i * d i) + ∑ i, (a i + d i) * r i) := by
      rw [← Finset.mul_sum Finset.univ (fun i => (2 * P) * (a i * d i) + (a i + d i) * r i) W,
        Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ (fun i => a i * d i) (2 * P)]
    _ ≤ W * ((2 * P) * (A * D) + (A + D) * (R * A)) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left had (by positivity)) hrd) hW
    _ = _ := by ring

/-- Coefficient jets bounded on the cell give a nonnegative remainder budget. -/
theorem tangentPhysicalFluxRemainderBudget_nonneg_of_jet_bound (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (k : ℕ) (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ l i j, i + j ≤ k → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w l) z| ≤ B l i j) :
    0 ≤ tangentPhysicalFluxRemainderBudget k B := by
  let u : smoothPeriodicFunctions 1 1 := ⟨fun _ => 1, contDiff_const, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  let U := smoothPeriodicHigherSobolevLinearMap 1 1 k u
  let a : PeriodicDerivativeIndex k := ⟨(0,0), by simp⟩
  let _ : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩
  have mass : ν Set.univ = 1 := by
    rw [unitMeasure_eq]
    exact measure_univ
  have one_norm : lpNorm (1 : (ℝ × ℝ) → ℝ) 2 ν = 1 := by
    rw [lpNorm_one' (by norm_num) (by simp)]
    simp [Measure.real, mass]
  have au : ‖U.val a‖ = 1 := by
    have e : ‖U.val a‖ = lpNorm (1 : (ℝ × ℝ) → ℝ) 2 ν :=
      norm_periodicRectangleL2_eq_lpNorm_of_ae (smoothPeriodicHigherSobolevJet_coe 1 1 k u a)
    exact e.trans one_norm
  have hU : 0 < ‖U‖ := by
    change 0 < ‖U.val‖
    have bound : ‖U.val a‖ ≤ ‖U.val‖ := norm_le_pi_norm U.val a
    rw [au] at bound
    exact zero_lt_one.trans_le bound
  have h := lpNorm_tangentPhysicalFlux_remainders_sum_le d hx hy k u B hB
  exact nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun _ _ => add_nonneg lpNorm_nonneg lpNorm_nonneg).trans h) hU

/-- The weighted test errors for every spatial derivative of the physical
currents through order `k`. -/
noncomputable def tangentAppendixTestFluxErrorSum (d : TorusLSVData) (k : ℕ) (w u : ℝ × ℝ → ℝ) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k,
    let M := mixedPartial (a.val.1.val,a.val.2.val)
    tangentAppendixTestFluxError w (M u) (M (tangentPriceCurrent d u)) (M (tangentFactorCurrent d u))
      (tangentPrincipalPriceCurrent d (M u)) (tangentPrincipalFactorCurrent d (M u))

set_option maxHeartbeats 2100000 in
/-- The explicit principal and remainder budgets bound the full weighted
spatial test error in the quadratic Appendix A norms. -/
theorem abs_tangentAppendixTestFluxErrorSum_le (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (k : ℕ) (u : smoothPeriodicFunctions 1 1) (hz : marginal 1 u.val = 0)
    (w : ℝ × ℝ → ℝ) (sw : ContDiff ℝ ∞ w) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ᵐ z ∂ν, |w z| ≤ W) (hwx : ∀ᵐ z ∂ν, |partialX w z| ≤ W) (hwy : ∀ᵐ z ∂ν, |partialY w z| ≤ W)
    (B : Fin 9 → ℕ → ℕ → ℝ)
    (hB : ∀ l i j, i + j ≤ k → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |mixedPartial (i,j) (fun w => tangentCurrentCoefficientVector d w l) z| ≤ B l i j) :
    let A := tangentAppendixStateNorm k u.val
    let D := tangentAppendixGradientNorm k u.val
    let P := periodicPhysicalPrincipalFluxBound d
    let R := tangentPhysicalFluxRemainderBudget k B
    |tangentAppendixTestFluxErrorSum d k w u.val| ≤ W * A * (2 * P * D + R * A) + W * R * A * D := by
  intro A D P R
  let M (a : PeriodicDerivativeIndex k) := mixedPartial (a.val.1.val,a.val.2.val)
  let V (a : PeriodicDerivativeIndex k) := M a u.val
  let X (a : PeriodicDerivativeIndex k) := M a (tangentPriceCurrent d u.val)
  let Y (a : PeriodicDerivativeIndex k) := M a (tangentFactorCurrent d u.val)
  let PX (a : PeriodicDerivativeIndex k) := tangentPrincipalPriceCurrent d (V a)
  let PY (a : PeriodicDerivativeIndex k) := tangentPrincipalFactorCurrent d (V a)
  let aNorm (a : PeriodicDerivativeIndex k) := lpNorm (V a) 2 ν
  let dNorm (a : PeriodicDerivativeIndex k) :=
    Real.sqrt ((lpNorm (partialX (V a)) 2 ν)^2 + (lpNorm (partialY (V a)) 2 ν)^2)
  let rNorm (a : PeriodicDerivativeIndex k) := lpNorm (X a - PX a) 2 ν + lpNorm (Y a - PY a) 2 ν
  let E (a : PeriodicDerivativeIndex k) := tangentAppendixTestFluxError w (V a) (X a) (Y a) (PX a) (PY a)
  have sV (a : PeriodicDerivativeIndex k) : ContDiff ℝ ∞ (V a) := mixedPartial_smooth _ _ u.prop.1
  have pV (a : PeriodicDerivativeIndex k) : PeriodicXY (V a) 1 1 :=
    mixedPartial_periodicXY _ u.prop.1 u.prop.2 _ _
  have zV (a : PeriodicDerivativeIndex k) : marginal 1 (V a) = 0 :=
    tangent_mixedPartial_zero_marginal 1 1 zero_le_one _ u.prop.1 u.prop.2 hz _
  have reg := tangent_torus_current_regularity d u.val u.prop.1 (by simpa only [hx,hy] using u.prop.2)
  have sPrice : ContDiff ℝ ∞ (tangentPriceCurrent d u.val) := reg.2.2.1.1
  have sFactor : ContDiff ℝ ∞ (tangentFactorCurrent d u.val) := reg.2.2.2.1
  let π := fun z : ℝ × ℝ => d.p z / d.q z.1
  let C := tangentMixedMultiplier d
  have sπ : ContDiff ℝ ∞ π := d.sp.div (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have bound (a : PeriodicDerivativeIndex k) :
      |E a| ≤ W * (aNorm a * (2 * P * dNorm a + rNorm a) + dNorm a * rNorm a) := by
    have sux := smooth_partialX _ (sV a)
    have suy := smooth_partialY _ (sV a)
    have cX : Continuous (X a) := (mixedPartial_smooth _ _ sPrice).continuous
    have cY : Continuous (Y a) := (mixedPartial_smooth _ _ sFactor).continuous
    have cPX : Continuous (PX a) := by
      let Q := fun x => marginal 1 (fun z => d.w z * partialX (V a) z) x
      have e : PX a = fun z => d.aw z / 2 * (partialX (V a) z - π z * Q z.1) + C z * partialY (V a) z :=
        funext fun z => tangent_principal_price_as_weighted d hy (V a) (sV a) (zV a) z
      have cQ : Continuous Q := (smooth_marginal 1 _ (d.smooth_w.mul sux)).continuous
      rw [e]
      exact ((d.smooth_aw.continuous.div_const 2).mul
        (sux.continuous.sub (sπ.continuous.mul (cQ.comp continuous_fst)))).add (sC.continuous.mul suy.continuous)
    have cPY : Continuous (PY a) :=
      ((((d.seta.comp contDiff_snd).pow 2).div_const 2).mul suy).continuous
    have hP := lpNorm_tangentPrincipalCurrents_le d hy (V a) (sV a) (pV a) (zV a)
    exact abs_tangentAppendixTestFluxError_le w (V a) (X a) (Y a) (PX a) (PY a) sw (sV a)
      cX cY cPX cPY W P hW hw hwx hwy hP.1 hP.2
  have hP : 0 ≤ P := (norm_nonneg _).trans (norm_periodicPhysicalPrincipalFlux_le d)
  have hR : 0 ≤ R := tangentPhysicalFluxRemainderBudget_nonneg_of_jet_bound d hx hy k B hB
  have hsum : (∑ a, rNorm a) ≤ R * A :=
    (lpNorm_tangentPhysicalFlux_remainders_sum_le d hx hy k u B hB).trans
      (mul_le_mul_of_nonneg_left (norm_smoothPeriodicHigherSobolevLinearMap_le_tangentAppendixStateNorm k u) hR)
  have hD : Real.sqrt (∑ a, dNorm a ^ 2) = D := by
    change Real.sqrt _ = tangentAppendixGradientNorm k u.val
    unfold tangentAppendixGradientNorm
    congr 1
    exact Finset.sum_congr rfl fun a _ => Real.sq_sqrt (by positivity)
  have h := tangent_sum_test_errors_le aNorm dNorm rNorm E W P R hW hP
    (fun _ => add_nonneg lpNorm_nonneg lpNorm_nonneg) bound hsum
  dsimp only at h
  rw [hD] at h
  exact h

end DufetelleMath.MathematicalFinance
