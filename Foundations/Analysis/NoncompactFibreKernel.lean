/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Foundations.MeasureTheory.MomentErrorBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Separated fibre kernels and their first commutators on the noncompact domain. -/

open Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The separated fibre operator over a noncompact integration coordinate. -/
noncomputable def noncompactFibreKernel
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (b₁ b₂ u : ℝ → Y → ℝ) (x : ℝ) (y : Y) : ℝ :=
  b₁ x y * ∫ z, b₂ x z * u x z ∂ν

/-- The price derivative commutator differentiates each kernel factor
under the local dominated derivative hypotheses. -/
theorem noncompactFibreKernel_deriv_x_sub
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {b₁ b₁x b₂ b₂x u ux : ℝ → Y → ℝ} {x : ℝ} {y : Y} {s : Set ℝ} {bound : Y → ℝ}
    (hb₁ : HasDerivAt (fun t => b₁ t y) (b₁x x y) x) (hs : s ∈ 𝓝 x)
    (hmeas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (fun z => b₂ t z * u t z) ν)
    (hint : Integrable (fun z => b₂ x z * u x z) ν)
    (hi₁ : Integrable (fun z => b₂x x z * u x z) ν)
    (hi₂ : Integrable (fun z => b₂ x z * ux x z) ν)
    (hbound : ∀ᵐ z ∂ν, ∀ t ∈ s, ‖b₂x t z * u t z + b₂ t z * ux t z‖ ≤ bound z)
    (hdom : Integrable bound ν)
    (hderiv : ∀ᵐ z ∂ν, ∀ t ∈ s,
      HasDerivAt (fun r => b₂ r z) (b₂x t z) t ∧ HasDerivAt (fun r => u r z) (ux t z) t) :
    deriv (fun t => noncompactFibreKernel ν b₁ b₂ u t y) x -
      noncompactFibreKernel ν b₁ b₂ ux x y =
      noncompactFibreKernel ν b₁x b₂ u x y + noncompactFibreKernel ν b₁ b₂x u x y := by
  have hd : ∀ᵐ z ∂ν, ∀ t ∈ s,
      HasDerivAt (fun r => b₂ r z * u r z) (b₂x t z * u t z + b₂ t z * ux t z) t := by
    filter_upwards [hderiv] with z hz t ht
    exact (hz t ht).1.mul (hz t ht).2
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint
    (hi₁.add hi₂).aestronglyMeasurable hbound hdom hd).2
  have hp : HasDerivAt (fun t => noncompactFibreKernel ν b₁ b₂ u t y) _ x := hb₁.mul h
  rw [hp.deriv,integral_add hi₁ hi₂]
  simp only [noncompactFibreKernel]
  ring

/-- Integration by parts along a Euclidean fibre coordinate. Integrable
products provide the vanishing boundary values and Fubini supplies the
remaining factor coordinates. -/
theorem noncompactFibreKernel_integral_mul_deriv_eq_neg
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {b bz u uz : ℝ × Y → ℝ}
    (hb : ∀ᵐ v ∂ν, ∀ z, HasDerivAt (fun s => b (s,v)) (bz (z,v)) z)
    (hu : ∀ᵐ v ∂ν, ∀ z, HasDerivAt (fun s => u (s,v)) (uz (z,v)) z)
    (hbu : Integrable (b*u) (volume.prod ν))
    (hbuz : Integrable (b*uz) (volume.prod ν))
    (hbzu : Integrable (bz*u) (volume.prod ν)) :
    (∫ p, b p * uz p ∂volume.prod ν) = -∫ p, bz p * u p ∂volume.prod ν := by
  change (∫ p, (b*uz) p ∂volume.prod ν) = -∫ p, (bz*u) p ∂volume.prod ν
  rw [integral_prod_symm _ hbuz,integral_prod_symm _ hbzu,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hb,hu,hbu.prod_left_ae,hbuz.prod_left_ae,hbzu.prod_left_ae] with v hbv huv h₀ h₁ h₂
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun z _ => hbv z) (fun z _ => huv z)
    h₁ h₂ h₀

/-- The factor-coordinate derivative commutator transfers the input
derivative to the inside kernel coefficient, with a positive sign in
the commutator. -/
theorem noncompactFibreKernel_deriv_z_sub
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {b₁ b₁z b₂ b₂z u uz : ℝ → ℝ × Y → ℝ} {x z : ℝ} {y : Y}
    (hb₁ : HasDerivAt (fun s => b₁ x (s,y)) (b₁z x (z,y)) z)
    (hb₂ : ∀ᵐ v ∂ν, ∀ s, HasDerivAt (fun t => b₂ x (t,v)) (b₂z x (s,v)) s)
    (hu : ∀ᵐ v ∂ν, ∀ s, HasDerivAt (fun t => u x (t,v)) (uz x (s,v)) s)
    (hbu : Integrable (b₂ x * u x) (volume.prod ν))
    (hbuz : Integrable (b₂ x * uz x) (volume.prod ν))
    (hbzu : Integrable (b₂z x * u x) (volume.prod ν)) :
    deriv (fun s => noncompactFibreKernel (volume.prod ν) b₁ b₂ u x (s,y)) z -
      noncompactFibreKernel (volume.prod ν) b₁ b₂ uz x (z,y) =
      noncompactFibreKernel (volume.prod ν) b₁z b₂ u x (z,y) +
        noncompactFibreKernel (volume.prod ν) b₁ b₂z u x (z,y) := by
  have h := noncompactFibreKernel_integral_mul_deriv_eq_neg ν hb₂ hu hbu hbuz hbzu
  have hd : HasDerivAt (fun s => noncompactFibreKernel (volume.prod ν) b₁ b₂ u x (s,y))
      (noncompactFibreKernel (volume.prod ν) b₁z b₂ u x (z,y)) z := hb₁.mul_const _
  rw [hd.deriv]
  simp only [noncompactFibreKernel,h]
  ring

/-- The (L^2) operator norm of a separated fibre kernel is bounded
by the product of the two coefficient norms. -/
theorem noncompactFibreKernel_rankOne_lpNorm_le
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {A B u : Y → ℝ} (hA : MemLp A 2 ν) (hB : MemLp B 2 ν) (hu : MemLp u 2 ν) :
    let Ku := fun y => A y * ∫ z, B z * u z ∂ν
    MemLp Ku 2 ν ∧ lpNorm Ku 2 ν ≤ lpNorm A 2 ν * lpNorm B 2 ν * lpNorm u 2 ν := by
  intro Ku
  let c := ∫ z, B z * u z ∂ν
  have hKu : Ku = c • A := by
    funext y
    exact mul_comm _ _
  have hNorm (f : Y → ℝ) (hf : AEStronglyMeasurable f ν) :
      lpNorm f 2 ν = Real.sqrt (∫ y, (f y)^2 ∂ν) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    rw [← one_div,Real.sqrt_eq_rpow]
  have hc : |c| ≤ lpNorm B 2 ν * lpNorm u 2 ν := by
    rw [hNorm B hB.aestronglyMeasurable,hNorm u hu.aestronglyMeasurable]
    have h := (norm_integral_le_integral_norm (μ := ν) (fun y => B y * u y)).trans
      (by simpa only [Real.norm_eq_abs,abs_mul] using LSV.integral_abs_mul_le_sqrt ν B u hB hu)
    exact h
  rw [hKu]
  refine ⟨hA.const_smul c,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]
  calc
    _ ≤ (lpNorm B 2 ν * lpNorm u 2 ν) * lpNorm A 2 ν :=
      mul_le_mul_of_nonneg_right hc lpNorm_nonneg
    _ = _ := by ring

/-- For the inverse-density energy norm, dividing the outside
coefficient by the square root of the test density and multiplying the
inside coefficient by it give the two factors of the operator bound. -/
theorem noncompactFibreKernel_weighted_rankOne_lpNorm_le
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {P A B u : Y → ℝ} (hP : ∀ y, 0 < P y)
    (hA : MemLp (fun y => A y / Real.sqrt (P y)) 2 ν)
    (hB : MemLp (fun y => B y * Real.sqrt (P y)) 2 ν)
    (hu : MemLp (fun y => u y / Real.sqrt (P y)) 2 ν) :
    let Ku := fun y => (A y * ∫ z, B z * u z ∂ν) / Real.sqrt (P y)
    MemLp Ku 2 ν ∧ lpNorm Ku 2 ν ≤
      lpNorm (fun y => A y / Real.sqrt (P y)) 2 ν *
      lpNorm (fun y => B y * Real.sqrt (P y)) 2 ν *
      lpNorm (fun y => u y / Real.sqrt (P y)) 2 ν := by
  intro Ku
  have he (z : Y) : (B z * Real.sqrt (P z)) * (u z / Real.sqrt (P z)) = B z * u z := by
    field_simp [(Real.sqrt_pos.2 (hP z)).ne']
  simpa only [he,div_mul_eq_mul_div] using
    (noncompactFibreKernel_rankOne_lpNorm_le ν hA hB hu)

end DufetelleMath.Analysis
