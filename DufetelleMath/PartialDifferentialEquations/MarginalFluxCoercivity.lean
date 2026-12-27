/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Lemma 15.6 on a factor fibre of the periodic cell, with unnormalised Lebesgue measure. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section
namespace LSV.CommonMarginal

abbrev fibreMeasure (L : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 L)
abbrev Fibre (L : ℝ) := Lp ℝ 2 (fibreMeasure L)
abbrev Shape (L : ℝ) := Lp ℝ ∞ (fibreMeasure L)

variable {L δ P : ℝ}

/-- Multiplication by the given variance on the factor fibre at fixed time. -/
def varianceMul (v : Shape L) : Fibre L →L[ℝ] Fibre L :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (fibreMeasure L) ∞ 2 2 v

private theorem mul_ae (v : Shape L) (z : Fibre L) :
    varianceMul v z =ᵐ[fibreMeasure L] fun y => v y * z y :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder v z

/-- The functional integrating the variance against a fibre. -/
def moment (v : Shape L) : Fibre L →L[ℝ] ℝ :=
  (innerSL ℝ (Lp.const 2 (fibreMeasure L) (1 : ℝ))).comp (varianceMul v)

private theorem inner_one (z : Fibre L) :
    ⟪Lp.const 2 (fibreMeasure L) (1 : ℝ), z⟫_ℝ = ∫ y, z y ∂fibreMeasure L := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (fibreMeasure L) (1 : ℝ)] with y hy
  change z y * (Lp.const 2 (fibreMeasure L) (1 : ℝ)) y = z y
  rw [hy]; exact mul_one _

theorem moment_eq_integral (v : Shape L) (z : Fibre L) :
    moment v z = ∫ y, v y * z y ∂fibreMeasure L := by
  change ⟪_, varianceMul v z⟫_ℝ = _
  rw [inner_one]
  exact integral_congr_ae (mul_ae v z)

/-- The unshifted price flux, with the marginal held fixed. -/
def flux (v : Shape L) (q : ℝ) (p : Fibre L) : Fibre L :=
  (q / moment v p) • varianceMul v p

/-- Formula (15.13) at the normalized density π = p/q. -/
def tangent (v : Shape L) (π : Fibre L) : Fibre L →L[ℝ] Fibre L :=
  (moment v π)⁻¹ • (varianceMul v -
    (moment v).smulRight ((moment v π)⁻¹ • varianceMul v π))

/-- The conditional density has mass one in the book's unnormalised measure. -/
def IsDensity (π : Fibre L) : Prop :=
  (0 ≤ᵐ[fibreMeasure L] π) ∧ (∫ y, π y ∂fibreMeasure L) = 1

private theorem norm_one (hL : 0 < L) :
    ‖Lp.const 2 (fibreMeasure L) (1 : ℝ)‖ = Real.sqrt L := by
  rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, norm_one, one_mul]
  rw [← Real.sqrt_eq_rpow]
  simp [fibreMeasure, measureReal_def, Real.volume_Ioc, hL.le]

private theorem mul_bounds (v : Shape L) (hδ₁ : δ < 1)
    (hv : ∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ)) (z : Fibre L) :
    ‖varianceMul v z‖ ≤ (1+δ)*‖z‖ ∧ ‖varianceMul v z - z‖ ≤ δ*‖z‖ := by
  constructor
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv, mul_ae v z] with y hy he
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hy.1] : 0 ≤ v y)]
    exact mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv, mul_ae v z, Lp.coeFn_sub (varianceMul v z) z] with y hy he hs
    change ‖(varianceMul v z - z) y‖ ≤ _
    rw [hs, Pi.sub_apply, he, ← sub_one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_nonneg _)

/-- A normalized nonnegative fibre gives a moment between the original variance bounds. -/
theorem moment_bounds (v : Shape L) (π : Fibre L) (hπ : IsDensity π)
    (hv : ∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ)) :
    moment v π ∈ Icc (1-δ) (1+δ) := by
  have hi := (Lp.memLp π).integrable (by norm_num)
  have hi' := (Lp.memLp (varianceMul v π)).integrable (by norm_num)
  have hmul := hi'.congr (mul_ae v π)
  rw [moment_eq_integral]
  constructor
  · calc
      _ = ∫ y, (1-δ)*π y ∂fibreMeasure L := by rw [integral_const_mul, hπ.2, mul_one]
      _ ≤ _ := integral_mono_ae (hi.const_mul _) hmul <| by
        filter_upwards [hv,hπ.1] with y hy hp using mul_le_mul_of_nonneg_right hy.1 hp
  · calc
      _ ≤ ∫ y, (1+δ)*π y ∂fibreMeasure L := integral_mono_ae hmul (hi.const_mul _) <| by
        filter_upwards [hv,hπ.1] with y hy hp using mul_le_mul_of_nonneg_right hy.2 hp
      _ = _ := by rw [integral_const_mul, hπ.2, mul_one]

/-- (15.14). The coefficient is retained even when it is nonpositive. -/
theorem _root_.DufetelleMath.PartialDifferentialEquations.marginal_preserving_flux_coercivity (hL : 0 < L) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (v : Shape L) (hv : ∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ))
    (π z : Fibre L) (hπ : IsDensity π) (hP : ‖π‖ ≤ P)
    (hz : (∫ y, z y ∂fibreMeasure L) = 0) :
    ((1-δ)/(1+δ) - (1+δ)*δ*P*Real.sqrt L/(1-δ)^2)*‖z‖^2 ≤
      ⟪z, tangent v π z⟫_ℝ := by
  let A := varianceMul v
  let e := Lp.const 2 (fibreMeasure L) (1 : ℝ)
  let M := moment v π
  have hm := moment_bounds v π hπ hv
  have hM : 0 < M := lt_of_lt_of_le (by linarith : 0 < 1-δ) hm.1
  have hV : 0 < 1+δ := by linarith
  have hP₀ := (norm_nonneg π).trans hP
  have ha := mul_bounds v hδ₁ hv z
  have hp := (mul_bounds v hδ₁ hv π).1.trans (mul_le_mul_of_nonneg_left hP hV.le)
  have hpert := (abs_real_inner_le_norm z (A z - z)).trans
    (mul_le_mul_of_nonneg_left ha.2 (norm_nonneg z))
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hpert
  have hdiag : (1-δ)*‖z‖^2 ≤ ⟪z,A z⟫_ℝ := by nlinarith [(abs_le.mp hpert).1]
  have hzero : ⟪e,z⟫_ℝ = 0 := (inner_one z).trans hz
  have hcenter := abs_real_inner_le_norm e (A z-z)
  rw [inner_sub_right, hzero, sub_zero, show ‖e‖ = Real.sqrt L from norm_one hL] at hcenter
  have hc : |moment v z| ≤ Real.sqrt L * (δ*‖z‖) :=
    hcenter.trans (mul_le_mul_of_nonneg_left ha.2 (Real.sqrt_nonneg _))
  have hcross := (abs_real_inner_le_norm z (A π)).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg z))
  have hs : M⁻¹ ≤ (1-δ)⁻¹ := inv_anti₀ (by linarith) hm.1
  have hi : (1+δ)⁻¹ ≤ M⁻¹ := inv_anti₀ hM hm.2
  have hd := mul_le_mul hi hdiag (by positivity) (inv_nonneg.mpr hM.le)
  have he := mul_le_mul (mul_le_mul hs hc (abs_nonneg _) (by positivity))
    (mul_le_mul hs hcross (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  have hab : M⁻¹ * moment v z * (M⁻¹ * ⟪z,A π⟫_ℝ) ≤
      (1-δ)⁻¹ * (Real.sqrt L * (δ*‖z‖)) * ((1-δ)⁻¹ * (‖z‖*((1+δ)*P))) := by
    refine (le_abs_self _).trans ?_
    simpa only [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)] using he
  change _ ≤ ⟪z, M⁻¹ • (A z - moment v z • M⁻¹ • A π)⟫_ℝ
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  simp only [div_eq_mul_inv, ← inv_pow]
  linarith only [hd, hab]

private theorem smul_difference_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s t : ℝ) (x y : E) :
    ‖s • x - t • y‖ ≤ |s| * ‖x-y‖ + |s-t| * ‖y‖ := by
  calc
    _ = ‖s • (x-y) + (s-t) • y‖ := by rw [smul_sub, sub_smul]; abel_nf
    _ ≤ _ := by simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (s • (x-y)) ((s-t) • y)

private theorem flux_normalized (v : Shape L) (q : ℝ) (hq : q ≠ 0) (π : Fibre L) :
    flux v q (q • π) = q • ((moment v π)⁻¹ • varianceMul v π) := by
  simp [flux, map_smul, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, hq, smul_smul,
    mul_comm]

/-- At p = qπ this is the Fréchet derivative on the entire real L² space,
with q fixed even on perturbations of nonzero mass. -/
theorem hasFDerivAt_flux (v : Shape L) (π : Fibre L) {q : ℝ} (hq : 0 < q)
    (hM : moment v π ≠ 0) :
    HasFDerivAt (flux v q) (tangent v π) (q • π) := by
  let A := varianceMul v
  let ℓ := moment v
  have hn : ℓ (q • π) ≠ 0 := by simpa only [map_smul, smul_eq_mul] using mul_ne_zero hq.ne' hM
  have hd := ((hasDerivAt_inv hn).comp_hasFDerivAt (q • π) ℓ.hasFDerivAt).smul A.hasFDerivAt
  have h := hd.const_smul q
  convert h using 1
  · funext p
    change (q / ℓ p) • A p = q • ((ℓ p)⁻¹ • A p)
    rw [div_eq_mul_inv, smul_smul]
  · apply ContinuousLinearMap.ext
    intro z
    simp only [tangent, smul_apply, sub_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, map_smul,
      smul_eq_mul, Function.comp_apply, smul_sub, smul_add, smul_smul, A, ℓ]
    have he₁ : q * (q * moment v π)⁻¹ = (moment v π)⁻¹ := by field_simp
    have he₂ : q * ((-((q * moment v π)^2)⁻¹ * moment v z) * q) =
        -((moment v π)⁻¹ * (moment v z * (moment v π)⁻¹)) := by field_simp
    rw [he₁, he₂]
    module

/-- Uniform C₀ of (15.15) and (15.17), in factored form. -/
def fluxBound (δ P L : ℝ) : ℝ :=
  (1-δ)⁻¹ * ((1+δ) + (Real.sqrt L*(1+δ))*((1-δ)⁻¹*((1+δ)*P)))

/-- (15.15)–(15.17). Both moments are computed from the respective densities.
The constants are independent of the two densities and of the common q ≥ q₀. -/
theorem lemma156_comparison (hL : 0 < L) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    {q₀ : ℝ} (hq₀ : 0 < q₀) :
    ∃ C₁ : ℝ, ∀ (v : Shape L), (∀ᵐ y ∂fibreMeasure L, v y ∈ Icc (1-δ) (1+δ)) →
      ∀ (q : ℝ), q₀ ≤ q → ∀ π₁ π₂ : Fibre L,
      IsDensity π₁ → IsDensity π₂ → ‖π₁‖ ≤ P → ‖π₂‖ ≤ P →
      let p₁ := q • π₁
      let p₂ := q • π₂
      ‖tangent v π₁‖ ≤ fluxBound δ P L ∧ ‖tangent v π₂‖ ≤ fluxBound δ P L ∧
      ‖tangent v π₁ - tangent v π₂‖ ≤ C₁*‖p₁-p₂‖ ∧
      ‖flux v q p₁ - flux v q p₂‖ ≤ fluxBound δ P L * ‖p₁-p₂‖ ∧
      |moment v π₁ - moment v π₂| ≤ ((1+δ)*Real.sqrt L/q₀) * ‖p₁-p₂‖ := by
  let V := 1+δ
  let R := (1-δ)⁻¹
  let B := Real.sqrt L * V
  let C := V + B*(R*(V*P))
  let C₀ := fluxBound δ P L
  let D := R^2*B
  let C₁ := D*C + R*(B*C₀)
  refine ⟨C₁/q₀, ?_⟩
  intro v hv q hq π₁ π₂ h₁ h₂ hP₁ hP₂ p₁ p₂
  have hqp := hq₀.trans_le hq
  have hV : 0 ≤ V := by dsimp [V]; linarith
  have hm : 0 < 1-δ := by linarith
  have hR : 0 ≤ R := inv_nonneg.mpr hm.le
  have hP := (norm_nonneg π₁).trans hP₁
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hV
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₀ : 0 ≤ C₀ := mul_nonneg hR hC
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁,D]; positivity
  let A := varianceMul v
  let ℓ := moment v
  let s (π : Fibre L) := (ℓ π)⁻¹
  let G (π : Fibre L) := s π • A π
  let K (π : Fibre L) := A - ℓ.smulRight (G π)
  have hA : ‖A‖ ≤ V := A.opNorm_le_bound hV (fun z => (mul_bounds v hδ₁ hv z).1)
  have hℓ : ‖ℓ‖ ≤ B := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm, norm_one hL]
    exact mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)
  have hs (π : Fibre L) (hπ : IsDensity π) : |s π| ≤ R := by
    have hlo := (moment_bounds v π hπ hv).1
    rw [abs_of_nonneg (inv_nonneg.mpr (hm.le.trans hlo))]
    exact inv_anti₀ hm hlo
  have hAπ (π : Fibre L) (hp : ‖π‖ ≤ P) : ‖A π‖ ≤ V*P :=
    (A.le_opNorm _).trans (mul_le_mul hA hp (norm_nonneg _) hV)
  have hK (π : Fibre L) (hπ : IsDensity π) (hp : ‖π‖ ≤ P) : ‖K π‖ ≤ C := by
    refine (norm_sub_le _ _).trans (add_le_add hA ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, show ‖G π‖ = |s π| * ‖A π‖ from norm_smul _ _]
    gcongr
    · exact hs π hπ
    · exact hAπ π hp
  have hT (π : Fibre L) (hπ : IsDensity π) (hp : ‖π‖ ≤ P) : ‖tangent v π‖ ≤ C₀ := by
    change ‖s π • K π‖ ≤ R*C
    rw [norm_smul]
    exact mul_le_mul (hs π hπ) (hK π hπ hp) (norm_nonneg _) hR
  refine ⟨hT π₁ h₁ hP₁, hT π₂ h₂ hP₂, ?_⟩
  let n := ‖π₁-π₂‖
  have hn : 0 ≤ n := norm_nonneg _
  have hdiff : |ℓ π₂ - ℓ π₁| ≤ B*n := by
    rw [abs_sub_comm, ← map_sub]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hℓ hn)
  have hsd : |s π₁-s π₂| ≤ D*n := by
    change |(ℓ π₁)⁻¹ - (ℓ π₂)⁻¹| ≤ _
    rw [inv_sub_inv' (hm.trans_le (moment_bounds v π₁ h₁ hv).1).ne'
      (hm.trans_le (moment_bounds v π₂ h₂ hv).1).ne', abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (hs π₁ h₁) hdiff (abs_nonneg _) hR) (hs π₂ h₂)
      (abs_nonneg _) (mul_nonneg hR (mul_nonneg hB hn))).trans_eq (by dsimp [D]; ring)
  have hAd : ‖A π₁-A π₂‖ ≤ V*n := by
    rw [← map_sub]; exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA hn)
  have hGd : ‖G π₁-G π₂‖ ≤ C₀*n := by
    refine (smul_difference_bound _ _ _ _).trans ((add_le_add
      (mul_le_mul (hs π₁ h₁) hAd (norm_nonneg _) hR)
      (mul_le_mul hsd (hAπ π₂ hP₂) (norm_nonneg _) (by dsimp [D]; positivity))).trans_eq ?_)
    change R*(V*n) + D*n*(V*P) = R*C*n
    dsimp [C,D]; ring
  have hKd : ‖K π₁-K π₂‖ ≤ B*(C₀*n) := by
    have he : K π₁-K π₂ = -ℓ.smulRight (G π₁-G π₂) := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [K, sub_apply, neg_apply,
        ContinuousLinearMap.smulRight_apply, smul_sub]
      abel
    rw [he, norm_neg, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul hℓ hGd (norm_nonneg _) hB
  have hp : ‖p₁-p₂‖ = q*n := by
    change ‖q • π₁ - q • π₂‖ = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hqp]
  constructor
  · change ‖s π₁ • K π₁ - s π₂ • K π₂‖ ≤ _
    refine (smul_difference_bound _ _ _ _).trans ((add_le_add
      (mul_le_mul (hs π₁ h₁) hKd (norm_nonneg _) hR)
      (mul_le_mul hsd (hK π₂ h₂ hP₂) (norm_nonneg _) (by dsimp [D]; positivity))).trans ?_)
    rw [hp]
    calc
      _ = C₁*n := by dsimp [C₁]; ring
      _ = C₁/q₀*(q₀*n) := by field_simp
      _ ≤ _ := by gcongr
  · constructor
    · change ‖flux v q (q • π₁) - flux v q (q • π₂)‖ ≤ _
      rw [flux_normalized v q hqp.ne', flux_normalized v q hqp.ne', ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hqp, hp]
      exact (mul_le_mul_of_nonneg_left hGd hqp.le).trans_eq (by ring)
    · rw [abs_sub_comm, hp, mul_comm (1+δ) (Real.sqrt L)]
      refine hdiff.trans ?_
      calc
        B*n = B/q₀*(q₀*n) := by field_simp
        _ ≤ _ := by gcongr
/-- Exact difference of the two nonlinear fluxes along the common-marginal
affine space. Each side uses the moment belonging to its own density. -/
theorem flux_difference_eq_tangent (v : Shape L) (π₁ π₂ : Fibre L)
    {q : ℝ} (hq : 0 < q) (h₁ : moment v π₁ ≠ 0) (h₂ : moment v π₂ ≠ 0) :
    flux v q (q • π₁) - flux v q (q • π₂) =
      (moment v π₂ / moment v π₁) • tangent v π₂ (q • π₁ - q • π₂) := by
  rw [flux_normalized v q hq.ne', flux_normalized v q hq.ne']
  simp only [tangent, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    map_sub, map_smul]
  match_scalars <;> field_simp
  ring

end LSV.CommonMarginal
