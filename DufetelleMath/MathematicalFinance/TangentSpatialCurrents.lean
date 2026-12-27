/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentMarginalProjection
import DufetelleMath.MathematicalFinance.TangentPrincipalEnergy
import DufetelleMath.MathematicalFinance.RelativeCrossFlux
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Decomposition of the spatial currents of the periodic calibrated tangent. -/

open MeasureTheory Set LSV
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

/-- The kernel in the logarithmic variation of the conditional moment. -/
noncomputable def tangentMomentKernel (Ly : ℝ) (p v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (v z / classicalConditionalMoment Ly p v z.1 - 1) / marginal Ly p z.1

/-- The first variation of the logarithmic conditional moment on each fibre. -/
noncomputable def tangentMomentDirection (Ly : ℝ) (k u : ℝ × ℝ → ℝ) : ℝ → ℝ :=
  marginal Ly (fun z => k z * u z)

/-- The diagonal tangent profile in the manuscript's convention for `ℓ`. -/
theorem tangentPriceFlux_eq_momentDirection (Ly : ℝ) (p v u : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    (x y : ℝ) (hu : IntegrableOn (fun s => u (x,s)) (Icc 0 Ly))
    (hvu : IntegrableOn (fun s => v (x,s) * u (x,s)) (Icc 0 Ly))
    (hq : marginal Ly p x ≠ 0) (hA : marginal Ly (fun z => v z * p z) x ≠ 0) :
    tangentPriceFlux Ly p v u a (x,y) =
      (a x * (v (x,y) / classicalConditionalMoment Ly p v x)) *
        (u (x,y) - p (x,y) * tangentMomentDirection Ly (tangentMomentKernel Ly p v) u x) := by
  let ν := volume.restrict (Icc (0 : ℝ) Ly)
  let p₁ := fun s => p (x,s)
  let v₁ := fun s => v (x,s)
  let u₁ := fun s => u (x,s)
  have hd := RelativeFlux.densityVariation_eq ν p₁ v₁ u₁ y hq hA
  have hm := RelativeFlux.densityMomentVariation_eq ν p₁ v₁ u₁ hu hvu hq hA
  change a x * RelativeFlux.fluxVariation ν p₁ (v₁ * p₁) u₁ (v₁ * u₁) y = _
  rw [hd, hm]
  simp only [RelativeFlux.flux, Pi.mul_apply]
  have he : tangentMomentDirection Ly (tangentMomentKernel Ly p v) u x =
      (∫ s, (v₁ s / classicalConditionalMoment Ly p v x - 1) * u₁ s ∂ν) /
        marginal Ly p x := by
    rw [← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by
      change (v₁ s / classicalConditionalMoment Ly p v x - 1) / marginal Ly p x * u₁ s = _
      ring)
  rw [he]
  change a x * (v₁ y / ((∫ s, v₁ s * p₁ s ∂ν) / ∫ s, p₁ s ∂ν) * u₁ y - _) = _
  dsimp only [classicalConditionalMoment, marginal, p₁, v₁, u₁, ν] at *
  field_simp

/-- The derivative of the logarithmic moment direction separates the price
variation of the kernel from the price derivative of the perturbation. -/
theorem hasDerivAt_tangentMomentDirection (Ly : ℝ) (k u : ℝ × ℝ → ℝ)
    (ck : ContDiff ℝ 1 k) (cu : ContDiff ℝ 1 u) (x : ℝ) :
    HasDerivAt (tangentMomentDirection Ly k u)
      (marginal Ly (fun z => partialX k z * u z) x +
        marginal Ly (fun z => k z * partialX u z) x) x := by
  have h := marginal_derivative_of_contDiff_one Ly (fun z => k z * u z) (ck.mul cu) x
  have hprod (z : ℝ × ℝ) : partialX (fun s => k s * u s) z = partialX k z * u z + k z * partialX u z := by
    obtain ⟨s,y⟩ := z
    exact (hasDerivAt_partialX_slice_of_contDiff_one _ (ck.mul cu) s y).unique
      ((hasDerivAt_partialX_slice_of_contDiff_one _ ck s y).mul
        (hasDerivAt_partialX_slice_of_contDiff_one _ cu s y))
  rw [show marginal Ly (partialX (fun z => k z * u z)) x = _ from ?_] at h
  · exact h
  · unfold marginal
    simp_rw [hprod]
    have cc : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
    have iK : IntegrableOn (fun y => partialX k (x,y) * u (x,y)) (Icc 0 Ly) :=
      (((continuous_partialX_of_contDiff_one _ ck).mul cu.continuous).comp cc).integrableOn_Icc
    have iU : IntegrableOn (fun y => k (x,y) * partialX u (x,y)) (Icc 0 Ly) :=
      ((ck.continuous.mul (continuous_partialX_of_contDiff_one _ cu)).comp cc).integrableOn_Icc
    exact integral_add iK iU

/-- The diagonal profile for a separated moment kernel, with coefficient `a m`. -/
noncomputable def tangentDiagonalProfile (Ly : ℝ) (c p k u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  c z * u z - c z * p z * tangentMomentDirection Ly k u z.1

/-- The crossed profile has one half of the same conditional moment variation. -/
noncomputable def tangentCrossedProfile (Ly : ℝ) (C p k u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  C z * u z - (C z * p z / 2) * tangentMomentDirection Ly k u z.1

/-- Exact horizontal current decomposition into a principal term and three
terms that only use the undifferentiated perturbation. -/
theorem tangent_horizontal_current_decomposition (Ly : ℝ) (c C p k u : ℝ × ℝ → ℝ)
    (hc : ContDiff ℝ 1 c) (hC : ContDiff ℝ 1 C) (hp : ContDiff ℝ 1 p)
    (hk : ContDiff ℝ 1 k) (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    let z := (x,y)
    let T := tangentDiagonalProfile Ly c p k u
    let S := tangentCrossedProfile Ly C p k u
    let ℓ := tangentMomentDirection Ly k u x
    (partialX T z + T z) / 2 + partialY S z =
      c z / 2 * (partialX u z - p z * marginal Ly (fun w => k w * partialX u w) x) +
      C z * partialY u z +
      ((partialX c z + c z) / 2 + partialY C z) * u z -
      ((partialX (fun w => c w * p w) z + c z * p z + partialY (fun w => C w * p w) z) / 2) * ℓ -
      (c z * p z / 2) * marginal Ly (fun w => partialX k w * u w) x := by
  intro z T S ℓ
  have dℓ := hasDerivAt_tangentMomentDirection Ly k u hk hu x
  have dc := hasDerivAt_partialX_slice_of_contDiff_one c hc x y
  have du := hasDerivAt_partialX_slice_of_contDiff_one u hu x y
  have dcp := hasDerivAt_partialX_slice_of_contDiff_one _ (hc.mul hp) x y
  have dC := hasDerivAt_partialY_slice_of_contDiff_one C hC x y
  have dUy := hasDerivAt_partialY_slice_of_contDiff_one u hu x y
  have dCp := hasDerivAt_partialY_slice_of_contDiff_one _ (hC.mul hp) x y
  have cℓ : ContDiff ℝ 1 (tangentMomentDirection Ly k u) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun s => (hasDerivAt_tangentMomentDirection Ly k u hk hu s).differentiableAt, ?_⟩
    rw [show deriv (tangentMomentDirection Ly k u) = fun s =>
      marginal Ly (fun w => partialX k w * u w) s + marginal Ly (fun w => k w * partialX u w) s from
        funext fun s => (hasDerivAt_tangentMomentDirection Ly k u hk hu s).deriv]
    exact (continuous_parametric_integral_of_continuous
      ((continuous_partialX_of_contDiff_one _ hk).mul hu.continuous) isCompact_Icc).add
        (continuous_parametric_integral_of_continuous
          (hk.continuous.mul (continuous_partialX_of_contDiff_one _ hu)) isCompact_Icc)
  have cT : ContDiff ℝ 1 T :=
    (hc.mul hu).sub ((hc.mul hp).mul (cℓ.comp contDiff_fst))
  have cS : ContDiff ℝ 1 S :=
    (hC.mul hu).sub (((hC.mul hp).div_const 2).mul (cℓ.comp contDiff_fst))
  have hTx := (hasDerivAt_partialX_slice_of_contDiff_one T cT x y).unique
    ((dc.mul du).sub (dcp.mul dℓ))
  have hSy := (hasDerivAt_partialY_slice_of_contDiff_one S cS x y).unique
    ((dC.mul dUy).sub ((dCp.div_const 2).mul (hasDerivAt_const y ℓ)))
  change partialX T (x,y) = _ at hTx
  change partialY S (x,y) = _ at hSy
  rw [show z = (x,y) from rfl, hTx, hSy]
  dsimp only [T, tangentDiagonalProfile, ℓ, z]
  ring

/-- The price derivative retains zero marginal because the perturbation has zero
marginal as a function of the price coordinate. -/
theorem tangent_zero_marginal_partialX (Ly : ℝ) (u : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hzero : marginal Ly u = 0) :
    marginal Ly (partialX u) = 0 := by
  funext x
  have hd := (marginal_derivative_of_contDiff_one Ly u hu x).deriv
  rw [hzero] at hd
  simpa using hd.symm

/-- The normalized price score gives exactly the mean subtracted in the
horizontal principal form. The term from the ordinary marginal vanishes. -/
theorem tangent_price_moment_projection (Ly : ℝ) (p v u : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ 1 u) (hzero : marginal Ly u = 0) (cv : Continuous v)
    (x y : ℝ)
    (hπ : AEMeasurable (fun s => p (x,s) / marginal Ly p x) (volume.restrict (Icc 0 Ly)))
    (hπpos : ∀ᵐ s ∂volume.restrict (Icc 0 Ly), 0 < p (x,s) / marginal Ly p x) :
    let π := fun s => p (x,s) / marginal Ly p x
    let m := fun s => v (x,s) / classicalConditionalMoment Ly p v x
    let μ := (volume.restrict (Icc 0 Ly)).withDensity (fun s => ENNReal.ofReal (π s))
    p (x,y) * marginal Ly (fun w => tangentMomentKernel Ly p v w * partialX u w) x =
      π y * tangentTiltedMean μ m (fun s => partialX u (x,s) / π s) := by
  intro π m μ
  let ν := volume.restrict (Icc (0 : ℝ) Ly)
  have huv : Integrable (fun s => m s * partialX u (x,s)) ν := by
    have cc : Continuous (fun s : ℝ => (x,s)) := continuous_const.prodMk continuous_id
    exact (((cv.comp cc).div_const _).mul ((continuous_partialX_of_contDiff_one _ hu).comp cc)).integrableOn_Icc
  have hux : Integrable (fun s => partialX u (x,s)) ν :=
    ((continuous_partialX_of_contDiff_one _ hu).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have hzero' : ∫ s, partialX u (x,s) ∂ν = 0 := congrFun (tangent_zero_marginal_partialX Ly u hu hzero) x
  have htilt : tangentTiltedMean μ m (fun s => partialX u (x,s) / π s) =
      ∫ s, m s * partialX u (x,s) ∂ν := by
    unfold tangentTiltedMean
    change (∫ s, m s * (partialX u (x,s) / π s) ∂ν.withDensity (fun t => ENNReal.ofReal (π t))) = _
    rw [LSV.integral_withDensity_ofReal ν π hπ (hπpos.mono fun _ h => h.le)]
    apply integral_congr_ae
    filter_upwards [hπpos] with s hs
    have hπs : π s ≠ 0 := hs.ne'
    field_simp [hπs]
  have hkernel : marginal Ly (fun w => tangentMomentKernel Ly p v w * partialX u w) x =
      (∫ s, m s * partialX u (x,s) ∂ν) / marginal Ly p x := by
    change (∫ s, ((m s - 1) / marginal Ly p x) * partialX u (x,s) ∂ν) = _
    simp_rw [show ∀ s, ((m s - 1) / marginal Ly p x) * partialX u (x,s) =
      (m s * partialX u (x,s) - partialX u (x,s)) / marginal Ly p x from fun s => by ring]
    rw [integral_div, integral_sub huv hux, hzero', sub_zero]
  rw [hkernel, htilt]
  dsimp only [π]
  ring

/-- Exact factor current decomposition. Its sole lower-order term is a
multiplication by the differentiated variance and the original drift. -/
theorem tangent_vertical_current_decomposition (E b u : ℝ × ℝ → ℝ)
    (hE : ContDiff ℝ 1 E) (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    partialY (fun w => E w * u w) (x,y) / 2 - b (x,y) * u (x,y) =
      E (x,y) / 2 * partialY u (x,y) + (partialY E (x,y) / 2 - b (x,y)) * u (x,y) := by
  have hprod := (hasDerivAt_partialY_slice_of_contDiff_one _ (hE.mul hu) x y).unique
      ((hasDerivAt_partialY_slice_of_contDiff_one _ hE x y).mul
        (hasDerivAt_partialY_slice_of_contDiff_one _ hu x y))
  rw [hprod]
  ring

/-- The lower-order horizontal current is bounded in square norm by the
undifferentiated perturbation, uniformly over a unit-period fibre. -/
theorem tangent_horizontal_remainder_sq_integral
    (A B D k kx u : ℝ → ℝ) (A₀ B₀ D₀ K₀ K₁ : ℝ)
    (cA : Continuous A) (cB : Continuous B) (cD : Continuous D)
    (ck : Continuous k) (ckx : Continuous kx) (cu : Continuous u)
    (hA : ∀ y ∈ Icc (0 : ℝ) 1, |A y| ≤ A₀) (hB : ∀ y ∈ Icc (0 : ℝ) 1, |B y| ≤ B₀)
    (hD : ∀ y ∈ Icc (0 : ℝ) 1, |D y| ≤ D₀) (hk : ∀ y ∈ Icc (0 : ℝ) 1, |k y| ≤ K₀)
    (hkx : ∀ y ∈ Icc (0 : ℝ) 1, |kx y| ≤ K₁) :
    let ℓ := ∫ s in (0 : ℝ)..1, k s * u s
    let ℓx := ∫ s in (0 : ℝ)..1, kx s * u s
    (∫ y in (0 : ℝ)..1, (A y * u y - B y * ℓ - D y * ℓx)^2) ≤
      3 * (A₀^2 + B₀^2 * K₀^2 + D₀^2 * K₁^2) * ∫ y in (0 : ℝ)..1, (u y)^2 := by
  intro ℓ ℓx
  let U := ∫ y in (0 : ℝ)..1, (u y)^2
  let K := B₀^2 * K₀^2 + D₀^2 * K₁^2
  have hpoint (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (A y * u y - B y * ℓ - D y * ℓx)^2 ≤ 3 * (A₀^2 * (u y)^2 + K * U) := by
    have hb : (B y * ℓ)^2 ≤ B₀^2 * K₀^2 * U :=
      Analysis.fibreKernel_sq_le (a := fun _ s => B s) (b := fun _ s => k s) (u := fun _ s => u s)
        (x := 0) ck cu (hB y hy) hk
    have hd : (D y * ℓx)^2 ≤ D₀^2 * K₁^2 * U :=
      Analysis.fibreKernel_sq_le (a := fun _ s => D s) (b := fun _ s => kx s) (u := fun _ s => u s)
        (x := 0) ckx cu (hD y hy) hkx
    have ha : (A y * u y)^2 ≤ A₀^2 * (u y)^2 := by
      rw [mul_pow, ← sq_abs (A y)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hA y hy) 2) (sq_nonneg _)
    have he (v b d : ℝ) : (v - b - d)^2 ≤ 3 * (v^2 + b^2 + d^2) := by
      nlinarith only [sq_nonneg (v + b), sq_nonneg (v + d), sq_nonneg (b - d)]
    refine (he _ _ _).trans ?_
    dsimp only [K]
    nlinarith only [ha, hb, hd]
  have i₁ : IntervalIntegrable (fun y => (A y * u y - B y * ℓ - D y * ℓx)^2) volume 0 1 :=
    ((((cA.mul cu).sub (cB.mul continuous_const)).sub (cD.mul continuous_const)).pow 2).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun y => A₀^2 * (u y)^2) volume 0 1 :=
    (continuous_const.mul (cu.pow 2)).intervalIntegrable _ _
  have i₃ : IntervalIntegrable (fun _ : ℝ => K * U) volume 0 1 := continuous_const.intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on zero_le_one i₁ ((i₂.add i₃).const_mul 3) hpoint).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i₂ i₃,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  change 3 * (A₀^2 * U + K * U) = _
  dsimp only [K, U]
  ring


private theorem continuous_unit_fibreIntegral (F : ℝ × ℝ → ℝ) (cF : Continuous F) :
    Continuous (fun x => ∫ y in (0 : ℝ)..1, F (x,y)) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => F (x,y)) cF (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact h

/-- The horizontal remainder bound with prescribed coefficient bounds.
Keeping the bounds explicit allows the same constant on every time slice. -/
theorem tangent_horizontal_remainder_sq_torus_of_bounds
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
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (A (x,y) * u (x,y) - B (x,y) * ℓ x - D (x,y) * ℓx x)^2) ≤
      3 * (A₀^2 + B₀^2 * K₀^2 + D₀^2 * K₁^2) *
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u (x,y))^2 := by
  intro ℓ ℓx
  have cℓ : Continuous ℓ := continuous_unit_fibreIntegral (fun w => k w * u w) (ck.mul cu)
  have cℓx : Continuous ℓx := continuous_unit_fibreIntegral (fun w => kx w * u w) (ckx.mul cu)
  have cF : Continuous (fun w : ℝ × ℝ => (A w * u w - B w * ℓ w.1 - D w * ℓx w.1)^2) :=
    (((cA.mul cu).sub (cB.mul (cℓ.comp continuous_fst))).sub (cD.mul (cℓx.comp continuous_fst))).pow 2
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((continuous_unit_fibreIntegral _ cF).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_unit_fibreIntegral _ (cu.pow 2))).intervalIntegrable _ _) ?_
  intro x hx
  have cp : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  exact tangent_horizontal_remainder_sq_integral (fun y => A (x,y)) (fun y => B (x,y))
    (fun y => D (x,y)) (fun y => k (x,y)) (fun y => kx (x,y)) (fun y => u (x,y)) A₀ B₀ D₀ K₀ K₁
    (cA.comp cp) (cB.comp cp) (cD.comp cp) (ck.comp cp) (ckx.comp cp) (cu.comp cp)
    (fun y hy => hA (x,y) ⟨hx,hy⟩)
    (fun y hy => hB (x,y) ⟨hx,hy⟩)
    (fun y hy => hD (x,y) ⟨hx,hy⟩)
    (fun y hy => hk (x,y) ⟨hx,hy⟩)
    (fun y hy => hkx (x,y) ⟨hx,hy⟩)

/-- The lower-order horizontal current has a square-integral bound on the
whole unit torus with a constant depending only on the coefficients. -/
theorem tangent_horizontal_remainder_sq_torus
    (A B D k kx : ℝ × ℝ → ℝ)
    (cA : Continuous A) (cB : Continuous B) (cD : Continuous D)
    (ck : Continuous k) (ckx : Continuous kx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ × ℝ → ℝ, Continuous u →
      let ℓ := fun x => ∫ s in (0 : ℝ)..1, k (x,s) * u (x,s)
      let ℓx := fun x => ∫ s in (0 : ℝ)..1, kx (x,s) * u (x,s)
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (A (x,y) * u (x,y) - B (x,y) * ℓ x - D (x,y) * ℓx x)^2) ≤
        C * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u (x,y))^2 := by
  let R := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A₀,hA⟩ := hR.exists_bound_of_continuousOn cA.continuousOn
  obtain ⟨B₀,hB⟩ := hR.exists_bound_of_continuousOn cB.continuousOn
  obtain ⟨D₀,hD⟩ := hR.exists_bound_of_continuousOn cD.continuousOn
  obtain ⟨K₀,hk⟩ := hR.exists_bound_of_continuousOn ck.continuousOn
  obtain ⟨K₁,hkx⟩ := hR.exists_bound_of_continuousOn ckx.continuousOn
  refine ⟨3 * (A₀^2 + B₀^2 * K₀^2 + D₀^2 * K₁^2), by positivity, ?_⟩
  intro u cu
  exact tangent_horizontal_remainder_sq_torus_of_bounds A B D k kx u A₀ B₀ D₀ K₀ K₁
    cA cB cD ck ckx cu
    (fun z hz => by simpa only [Real.norm_eq_abs] using hA z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hB z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hD z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hk z hz)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hkx z hz)

end DufetelleMath.MathematicalFinance

namespace DufetelleMath.MathematicalFinance.RelativeFlux

/-- The derivative of the actual mixed flux in a density direction, with the
variance held fixed. The logarithmic moment variation has coefficient one half. -/
theorem hasDerivAt_crossFlux_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p v u : Ω → ℝ) (x : Ω) (hp : Integrable p μ) (hvp : Integrable (v * p) μ)
    (hu : Integrable u μ) (hvu : Integrable (v * u) μ)
    (hq : 0 < ∫ y, p y ∂μ) (hA : 0 < ∫ y, v y * p y ∂μ)
    (hpx : 0 < p x) (hvx : 0 < v x) :
    let M := (∫ y, v y * p y ∂μ) / ∫ y, p y ∂μ
    let ℓ := (∫ y, v y * u y ∂μ) / (∫ y, v y * p y ∂μ) - (∫ y, u y ∂μ) / ∫ y, p y ∂μ
    HasDerivAt (fun t : ℝ => crossFlux μ (fun y => p y + t * u y)
      (fun y => v y * (p y + t * u y)) x)
      (Real.sqrt (v x / M) * (u x - p x * ℓ / 2)) 0 := by
  intro M ℓ
  let m := v x / M
  have hm : 0 < m := div_pos hvx (div_pos hA hq)
  have he : flux μ p (v * p) x = m * p x := by
    change ((∫ y, p y ∂μ) / ∫ y, v y * p y ∂μ) * (v x * p x) = _
    dsimp [m, M]
    field_simp [hq.ne', hA.ne']
  let P := fun t : ℝ => p x + t * u x
  let F := fun t : ℝ => flux μ (fun y => p y + t * u y) (fun y => v y * (p y + t * u y)) x
  have dP : HasDerivAt P (u x) 0 := by
    simpa [P] using (hasDerivAt_id (0 : ℝ)).mul_const (u x) |>.const_add (p x)
  have dF : HasDerivAt F (m * (u x - p x * ℓ)) 0 := by
    have hd := hasDerivAt_flux μ p (v * p) u (v * u) x hp hvp hu hvu hq.ne' hA.ne'
    convert hd using 1
    · funext t
      unfold F
      congr 1
      funext y
      simp only [Pi.mul_apply]
      ring
    · rw [densityVariation_eq μ p v u x hq.ne' hA.ne', he]
      change m * (u x - p x * ℓ) = m * u x - m * p x * ℓ
      ring
  have hP0 : P 0 = p x := by simp [P]
  have hF0 : F 0 = m * p x := by
    unfold F
    simp only [zero_mul, add_zero]
    exact he
  have hpos : 0 < F 0 * P 0 := by rw [hF0, hP0]; positivity
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp 0 (dF.mul dP)
  convert h using 1
  · rfl
  · rw [hP0, hF0, mul_assoc m, ← pow_two (p x), Real.sqrt_mul hm.le, Real.sqrt_sq hpx.le]
    have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    field_simp [hs, hpx.ne']
    change Real.sqrt m * (u x * 2 - p x * ℓ) * Real.sqrt m = _
    calc
      _ = (Real.sqrt m)^2 * (u x * 2 - p x * ℓ) := by ring
      _ = _ := by rw [Real.sq_sqrt hm.le]; ring

end DufetelleMath.MathematicalFinance.RelativeFlux
