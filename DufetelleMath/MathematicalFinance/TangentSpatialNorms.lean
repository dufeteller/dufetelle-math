/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Foundations.MeasureTheory.DensityRootConvergence
import DufetelleMath.MathematicalFinance.TangentDualSource
import DufetelleMath.MathematicalFinance.TangentSpatialCurrents

/-! The physical Sobolev and current norms on the periodic rectangle. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

/-- On the unit torus the graph norm of the smooth test is bounded by the
sum of the perturbation norm and the Euclidean norm of its two derivatives. -/
theorem norm_smoothPeriodicSobolevTest_le_spatial_norm (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1) :
    let ν := rectangleMeasure 1 1
    ‖smoothPeriodicSobolevTest u su pu‖ ≤ lpNorm u 2 ν +
      Real.sqrt ((lpNorm (partialX u) 2 ν)^2 + (lpNorm (partialY u) 2 ν)^2) := by
  intro ν
  have hν : (cellMeasure 1).prod (cellMeasure 1) = ν := by
    simp [cellMeasure, ν, rectangleMeasure]
  let U := lpNorm u 2 ν
  let X := lpNorm (partialX u) 2 ν
  let Y := lpNorm (partialY u) 2 ν
  let G := Real.sqrt (X^2 + Y^2)
  have hX : X ≤ G := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hY : Y ≤ G := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hU₀ : 0 ≤ U := lpNorm_nonneg
  have hG₀ : 0 ≤ G := Real.sqrt_nonneg _
  change ‖smoothPeriodicSobolevJet 1 1 u su‖ ≤ U + G
  simp only [smoothPeriodicSobolevJet, Prod.norm_def, Lp.norm_toLp, hν, toReal_eLpNorm]
  change max U (max X Y) ≤ U + G
  exact max_le (le_add_of_nonneg_right hG₀)
    ((max_le hX hY).trans (le_add_of_nonneg_left hU₀))

/-- The spatial source bound in the physical norms of the unit torus. -/
theorem tangent_dual_source_le_spatial_norm (g u : ℝ × ℝ → ℝ)
    (cg : ContDiff ℝ ∞ g) (cu : ContDiff ℝ ∞ u)
    (pg : PeriodicXY g 1 1) (pu : PeriodicXY u 1 1) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ᵐ z ∂rectangleMeasure 1 1, ‖g z‖ ≤ B)
    (hgx : ∀ᵐ z ∂rectangleMeasure 1 1, ‖partialX g z‖ ≤ B)
    (hgy : ∀ᵐ z ∂rectangleMeasure 1 1, ‖partialY g z‖ ≤ B)
    (f : periodicSobolevHminusOne 1 1) :
    let ν := rectangleMeasure 1 1
    |f (smoothPeriodicSobolevTest (fun z => g z * u z) (cg.mul cu) (pg.mul pu))| ≤
      (2 * B) * ‖f‖ * (lpNorm u 2 ν +
        Real.sqrt ((lpNorm (partialX u) 2 ν)^2 + (lpNorm (partialY u) 2 ν)^2)) := by
  intro ν
  have hν : (cellMeasure 1).prod (cellMeasure 1) = ν := by
    simp [cellMeasure, ν, rectangleMeasure]
  have h := tangent_dual_source_le 1 1 g u cg cu pg pu B hB
    (by simpa only [hν] using hg) (by simpa only [hν] using hgx)
    (by simpa only [hν] using hgy) f
  rw [← mul_assoc, mul_comm ‖f‖ (2 * B)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (norm_smoothPeriodicSobolevTest_le_spatial_norm u cu pu) (by positivity))

/-- On the unit torus, the two ordinary interval integrals agree with
integration against the physical rectangle measure. -/
theorem tangent_unit_fibreIntegral_eq (F : ℝ × ℝ → ℝ) (cF : Continuous F) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x,y)) = ∫ z, F z ∂rectangleMeasure 1 1 := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact rectIntegral_eq_product_integral 1 1 F cF

theorem lpNorm_two_sq_eq {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (F : Z → ℝ) (hF : MemLp F 2 ν) : (lpNorm F 2 ν)^2 = ∫ z, (F z)^2 ∂ν := by
  rw [← toReal_eLpNorm, ← Lp.norm_toLp F hF]
  exact real_L2_norm_sq hF

/-- A fibrewise estimate with one pair of constants integrates to the actual
unweighted derivative energy on the torus. The current may contain the
nonlocal mean, held constant within each fibre. -/
theorem tangent_integrate_fibre_coercivity (u ux uy P : ℝ × ℝ → ℝ) (γ B : ℝ)
    (cu : Continuous u) (cux : Continuous ux) (cuy : Continuous uy) (cP : Continuous P)
    (h : ∀ x ∈ Icc (0 : ℝ) 1,
      γ * ((∫ y in (0 : ℝ)..1, (ux (x,y))^2) + ∫ y in (0 : ℝ)..1, (uy (x,y))^2) ≤
        (∫ y in (0 : ℝ)..1, P (x,y)) + B * ∫ y in (0 : ℝ)..1, (u (x,y))^2) :
    γ * ((∫ z, (ux z)^2 ∂rectangleMeasure 1 1) + ∫ z, (uy z)^2 ∂rectangleMeasure 1 1) ≤
      (∫ z, P z ∂rectangleMeasure 1 1) + B * ∫ z, (u z)^2 ∂rectangleMeasure 1 1 := by
  have intc (F : ℝ × ℝ → ℝ) (cF : Continuous F) :
      Continuous (fun x => ∫ y in (0 : ℝ)..1, F (x,y)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => F (x,y))
      cF isCompact_Icc
  have ix := (intc (fun z => (ux z)^2) (cux.pow 2)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have iy := (intc (fun z => (uy z)^2) (cuy.pow 2)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have iu := (intc (fun z => (u z)^2) (cu.pow 2)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have ip := (intc P cP).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hb := intervalIntegral.integral_mono_on zero_le_one ((ix.add iy).const_mul γ)
    (ip.add (iu.const_mul B)) h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ix iy,
    intervalIntegral.integral_add ip (iu.const_mul B), intervalIntegral.integral_const_mul,
    tangent_unit_fibreIntegral_eq (fun z => (ux z)^2) (cux.pow 2),
    tangent_unit_fibreIntegral_eq (fun z => (uy z)^2) (cuy.pow 2),
    tangent_unit_fibreIntegral_eq P cP,
    tangent_unit_fibreIntegral_eq (fun z => (u z)^2) (cu.pow 2)] at hb
  exact hb

/-- On the physical rectangle the lower-order factor current is uniformly
bounded in square norm by the perturbation, with a constant from its coefficient. -/
theorem tangent_vertical_remainder_sq_rectangle (Lx Ly : ℝ) (E b : ℝ × ℝ → ℝ)
    (hE : ContDiff ℝ ∞ E) (cb : Continuous b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ × ℝ → ℝ, Continuous u →
      (∫ z, ((partialY E z / 2 - b z) * u z)^2 ∂rectangleMeasure Lx Ly) ≤
        C * ∫ z, (u z)^2 ∂rectangleMeasure Lx Ly := by
  let A := fun z => partialY E z / 2 - b z
  have cA : Continuous A := ((smooth_partialY E hE).continuous.div_const 2).sub cb
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) cA.continuousOn
  refine ⟨B^2, sq_nonneg _, ?_⟩
  intro u cu
  let ν := rectangleMeasure Lx Ly
  have i₁ : Integrable (fun z => (A z * u z)^2) ν :=
    continuous_rect_integrable Lx Ly (fun x y => (A (x,y) * u (x,y))^2) ((cA.mul cu).pow 2)
  have i₂ : Integrable (fun z => (u z)^2) ν :=
    continuous_rect_integrable Lx Ly (fun x y => (u (x,y))^2) (cu.pow 2)
  rw [← integral_const_mul]
  refine integral_mono_ae i₁ (i₂.const_mul (B^2)) ?_
  filter_upwards [rectangleMeasure_ae_mem Lx Ly] with z hz
  have ha : |A z| ≤ B := by rw [← Real.norm_eq_abs]; exact hB z hz
  rw [mul_pow, ← sq_abs (A z)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _)

private theorem lpNorm_two_le_mul_of_squares {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (F u : Z → ℝ) (hF : MemLp F 2 ν) (hu : MemLp u 2 ν)
    (C : ℝ) (hC : 0 ≤ C)
    (h : (∫ z, (F z)^2 ∂ν) ≤ C * ∫ z, (u z)^2 ∂ν) :
    lpNorm F 2 ν ≤ Real.sqrt C * lpNorm u 2 ν := by
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg C) lpNorm_nonneg)).mp
  rw [mul_pow, Real.sq_sqrt hC, lpNorm_two_sq_eq F hF, lpNorm_two_sq_eq u hu]
  exact h

theorem rectangle_continuous_memLp_two (Lx Ly : ℝ) (F : ℝ × ℝ → ℝ) (cF : Continuous F) :
    MemLp F 2 (rectangleMeasure Lx Ly) :=
  (memLp_two_iff_integrable_sq cF.aestronglyMeasurable).2
    (continuous_rect_integrable Lx Ly (fun x y => (F (x,y))^2) (cF.pow 2))

/-- The nonlocal horizontal remainder in the physical L² norm, with an
explicit constant determined by any supplied coefficient bounds. -/
theorem tangent_horizontal_remainder_norm_torus_of_bounds
    (A B D k kx u : ℝ × ℝ → ℝ) (A₀ B₀ D₀ K₀ K₁ : ℝ)
    (cA : Continuous A) (cB : Continuous B) (cD : Continuous D)
    (ck : Continuous k) (ckx : Continuous kx) (cu : Continuous u)
    (hA : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |A z| ≤ A₀)
    (hB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |B z| ≤ B₀)
    (hD : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |D z| ≤ D₀)
    (hk : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |k z| ≤ K₀)
    (hkx : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |kx z| ≤ K₁) :
    let ℓ := fun x => ∫ s in (0 : ℝ)..1, k (x,s) * u (x,s)
    let ℓx := fun x => ∫ s in (0 : ℝ)..1, kx (x,s) * u (x,s)
    let R := fun z : ℝ × ℝ => A z * u z - B z * ℓ z.1 - D z * ℓx z.1
    lpNorm R 2 (rectangleMeasure 1 1) ≤
      Real.sqrt (3 * (A₀^2 + B₀^2 * K₀^2 + D₀^2 * K₁^2)) * lpNorm u 2 (rectangleMeasure 1 1) := by
  intro ℓ ℓx R
  let C := 3 * (A₀^2 + B₀^2 * K₀^2 + D₀^2 * K₁^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have intc (F : ℝ × ℝ → ℝ) (cF : Continuous F) :
      Continuous (fun x => ∫ y in (0 : ℝ)..1, F (x,y)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => F (x,y))
      cF isCompact_Icc
  have cℓ : Continuous ℓ := intc (fun z => k z * u z) (ck.mul cu)
  have cℓx : Continuous ℓx := intc (fun z => kx z * u z) (ckx.mul cu)
  have cR : Continuous R :=
    ((cA.mul cu).sub (cB.mul (cℓ.comp continuous_fst))).sub (cD.mul (cℓx.comp continuous_fst))
  refine lpNorm_two_le_mul_of_squares R u (rectangle_continuous_memLp_two 1 1 R cR)
    (rectangle_continuous_memLp_two 1 1 u cu) C hC ?_
  rw [← tangent_unit_fibreIntegral_eq (fun z => (R z)^2) (cR.pow 2),
    ← tangent_unit_fibreIntegral_eq (fun z => (u z)^2) (cu.pow 2)]
  exact tangent_horizontal_remainder_sq_torus_of_bounds A B D k kx u A₀ B₀ D₀ K₀ K₁
    cA cB cD ck ckx cu hA hB hD hk hkx

/-- The nonlocal horizontal remainder is a bounded linear estimate in the
physical L² norm, with a bound independent of the perturbation. -/
theorem tangent_horizontal_remainder_norm_torus (A B D k kx : ℝ × ℝ → ℝ)
    (cA : Continuous A) (cB : Continuous B) (cD : Continuous D)
    (ck : Continuous k) (ckx : Continuous kx) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ × ℝ → ℝ, Continuous u →
      let ℓ := fun x => ∫ s in (0 : ℝ)..1, k (x,s) * u (x,s)
      let ℓx := fun x => ∫ s in (0 : ℝ)..1, kx (x,s) * u (x,s)
      let R := fun z : ℝ × ℝ => A z * u z - B z * ℓ z.1 - D z * ℓx z.1
      lpNorm R 2 (rectangleMeasure 1 1) ≤ K * lpNorm u 2 (rectangleMeasure 1 1) := by
  let R := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A₀,hA⟩ := hc.exists_bound_of_continuousOn cA.continuousOn
  obtain ⟨B₀,hB⟩ := hc.exists_bound_of_continuousOn cB.continuousOn
  obtain ⟨D₀,hD⟩ := hc.exists_bound_of_continuousOn cD.continuousOn
  obtain ⟨K₀,hk⟩ := hc.exists_bound_of_continuousOn ck.continuousOn
  obtain ⟨K₁,hkx⟩ := hc.exists_bound_of_continuousOn ckx.continuousOn
  refine ⟨Real.sqrt (3 * (A₀^2 + B₀^2 * K₀^2 + D₀^2 * K₁^2)), Real.sqrt_nonneg _, fun u cu => ?_⟩
  exact tangent_horizontal_remainder_norm_torus_of_bounds A B D k kx u A₀ B₀ D₀ K₀ K₁
    cA cB cD ck ckx cu
    (fun z hz => by simpa only [Real.norm_eq_abs] using hA z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hB z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hD z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hk z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hkx z hz)

/-- The local lower-order factor current obeys the corresponding physical
L² bound on every finite rectangle. -/
theorem tangent_vertical_remainder_norm_rectangle (Lx Ly : ℝ) (E b : ℝ × ℝ → ℝ)
    (hE : ContDiff ℝ ∞ E) (cb : Continuous b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ × ℝ → ℝ, Continuous u →
      lpNorm (fun z => (partialY E z / 2 - b z) * u z) 2 (rectangleMeasure Lx Ly) ≤
        K * lpNorm u 2 (rectangleMeasure Lx Ly) := by
  obtain ⟨C,hC,h⟩ := tangent_vertical_remainder_sq_rectangle Lx Ly E b hE cb
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro u cu
  let R := fun z => (partialY E z / 2 - b z) * u z
  have cR : Continuous R := (((smooth_partialY E hE).continuous.div_const 2).sub cb).mul cu
  exact lpNorm_two_le_mul_of_squares R u (rectangle_continuous_memLp_two Lx Ly R cR)
    (rectangle_continuous_memLp_two Lx Ly u cu) C hC (h u cu)

/-- The uniform norm bound for multiplication by a coefficient bounded on
the physical rectangle. -/
theorem tangent_multiplier_norm_rectangle_le (Lx Ly : ℝ) (A u : ℝ × ℝ → ℝ) (B : ℝ)
    (cA : Continuous A) (cu : Continuous u) (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, |A z| ≤ B) :
    lpNorm (fun z => A z * u z) 2 (rectangleMeasure Lx Ly) ≤ B * lpNorm u 2 (rectangleMeasure Lx Ly) := by
  let R := fun z => A z * u z
  have cR : Continuous R := cA.mul cu
  have h := lpNorm_two_le_mul_of_squares R u
    (rectangle_continuous_memLp_two Lx Ly R cR) (rectangle_continuous_memLp_two Lx Ly u cu)
    (B^2) (sq_nonneg _)
  rw [Real.sqrt_sq hB₀] at h
  apply h
  have i₁ : Integrable (fun z => (R z)^2) (rectangleMeasure Lx Ly) :=
    continuous_rect_integrable Lx Ly (fun x y => (R (x,y))^2) (cR.pow 2)
  have i₂ : Integrable (fun z => (u z)^2) (rectangleMeasure Lx Ly) :=
    continuous_rect_integrable Lx Ly (fun x y => (u (x,y))^2) (cu.pow 2)
  rw [← integral_const_mul]
  refine integral_mono_ae i₁ (i₂.const_mul (B^2)) ?_
  filter_upwards [rectangleMeasure_ae_mem Lx Ly] with z hz
  change (A z * u z)^2 ≤ B^2 * (u z)^2
  rw [mul_pow, ← sq_abs (A z)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB z hz) 2) (sq_nonneg _)

/-- The horizontal principal current is controlled by the two derivative
norms with constants uniform over bounded families of coefficients. -/
theorem tangent_horizontal_principal_norm_torus_le (c C p k ux uy : ℝ × ℝ → ℝ)
    (L M N K : ℝ)
    (cc : Continuous c) (cC : Continuous C) (cp : Continuous p) (ck : Continuous k)
    (cx : Continuous ux) (cy : Continuous uy) (hN₀ : 0 ≤ N)
    (hL : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |c z / 2| ≤ L)
    (hM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |c z * p z / 2| ≤ M)
    (hN : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |C z| ≤ N)
    (hK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |k z| ≤ K) :
    let X := fun z : ℝ × ℝ =>
      c z / 2 * (ux z - p z * marginal 1 (fun w => k w * ux w) z.1) + C z * uy z
    lpNorm X 2 (rectangleMeasure 1 1) ≤
      Real.sqrt (3 * (L^2 + M^2 * K^2)) * lpNorm ux 2 (rectangleMeasure 1 1) +
        N * lpNorm uy 2 (rectangleMeasure 1 1) := by
  intro X
  let A := fun z : ℝ × ℝ =>
    c z / 2 * ux z - c z * p z / 2 * marginal 1 (fun w => k w * ux w) z.1
  let R := fun z : ℝ × ℝ => C z * uy z
  have hA := tangent_horizontal_remainder_norm_torus_of_bounds
    (fun z => c z / 2) (fun z => c z * p z / 2) (fun _ => 0) k (fun _ => 0) ux
    L M 0 K 0 (cc.div_const 2) ((cc.mul cp).div_const 2) continuous_const ck continuous_const cx
    hL hM (fun _ _ => by simp) hK (fun _ _ => by simp)
  have hA' : lpNorm A 2 (rectangleMeasure 1 1) ≤
      Real.sqrt (3 * (L^2 + M^2 * K^2)) * lpNorm ux 2 (rectangleMeasure 1 1) := by
    simpa only [A, marginal, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, sub_zero, add_zero] using hA
  have cA : Continuous A := ((cc.div_const 2).mul cx).sub
    (((cc.mul cp).div_const 2).mul ((continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun x y => k (x,y) * ux (x,y)) (ck.mul cx) isCompact_Icc).comp continuous_fst))
  have hXR : X = A + R := by
    funext z
    change c z / 2 * (ux z - p z * marginal 1 (fun w => k w * ux w) z.1) + C z * uy z =
      A z + R z
    dsimp only [A, R]
    ring
  rw [hXR]
  exact (lpNorm_add_le (g := R) (rectangle_continuous_memLp_two 1 1 A cA) (by norm_num)).trans
    (add_le_add hA' (tangent_multiplier_norm_rectangle_le 1 1 C uy N cC cy hN₀ hN))

end DufetelleMath.MathematicalFinance
