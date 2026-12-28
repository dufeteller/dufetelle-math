/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Differentiation of separated integral kernels in periodic divergence operators. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace DufetelleMath.Analysis

/-- The rank-one fibre operator with a unit-period integration coordinate. -/
noncomputable def fibreKernel (a b u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  a x y * ∫ z in (0 : ℝ)..1, b x z * u x z

/-- The commutator with the fibre derivative differentiates the two kernel factors.
The derivative of the input is transferred to the inner coefficient using matching
endpoint values. -/
theorem fibreKernel_deriv_y_sub {a ay b byy u uy : ℝ → ℝ → ℝ} {x y : ℝ}
    (ha : HasDerivAt (a x) (ay x y) y)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt (b x) (byy x z) z)
    (hu : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt (u x) (uy x z) z)
    (hb' : IntervalIntegrable (byy x) volume 0 1)
    (hu' : IntervalIntegrable (uy x) volume 0 1)
    (hbper : b x 1 = b x 0) (huper : u x 1 = u x 0) :
    deriv (fibreKernel a b u x) y - fibreKernel a b uy x y =
      fibreKernel ay b u x y + fibreKernel a byy u x y := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z hz => hb z (by simpa only [uIcc_of_le zero_le_one] using hz))
    (fun z hz => hu z (by simpa only [uIcc_of_le zero_le_one] using hz)) hb' hu'
  simp only [hbper, huper, sub_self, zero_sub] at hparts
  have hd : HasDerivAt (fibreKernel a b u x) (fibreKernel ay b u x y) y := ha.mul_const _
  rw [hd.deriv]
  simp only [fibreKernel, hparts]
  ring

/-- A spatial derivative transverse to the fibre differentiates the exterior
coefficient, the interior coefficient, and the input. The mixed products are
integrable under the stated local hypotheses. -/
theorem fibreKernel_hasDerivAt_x {a ax b bx u ux : ℝ → ℝ → ℝ}
    {x y : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (ha : HasDerivAt (fun t => a t y) (ax x y) x) (hs : s ∈ 𝓝 x)
    (hmeas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (fun z => b t z * u t z)
      (volume.restrict (Ι (0 : ℝ) 1)))
    (hint : IntervalIntegrable (fun z => b x z * u x z) volume 0 1)
    (hi₁ : IntervalIntegrable (fun z => bx x z * u x z) volume 0 1)
    (hi₂ : IntervalIntegrable (fun z => b x z * ux x z) volume 0 1)
    (hbound : ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) 1 → ∀ t ∈ s,
      ‖bx t z * u t z + b t z * ux t z‖ ≤ bound z)
    (hdom : IntervalIntegrable bound volume 0 1)
    (hderiv : ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) 1 → ∀ t ∈ s,
      HasDerivAt (fun r => b r z) (bx t z) t ∧ HasDerivAt (fun r => u r z) (ux t z) t) :
    HasDerivAt (fun t => fibreKernel a b u t y)
      (fibreKernel ax b u x y + fibreKernel a bx u x y + fibreKernel a b ux x y) x := by
  have hd : ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) 1 → ∀ t ∈ s,
      HasDerivAt (fun r => b r z * u r z) (bx t z * u t z + b t z * ux t z) t := by
    filter_upwards [hderiv] with z hz hz' t ht
    exact (hz hz' t ht).1.mul (hz hz' t ht).2
  have hm := (intervalIntegrable_iff.mp (hi₁.add hi₂)).aestronglyMeasurable
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint
    hm hbound hdom hd).2
  have hp := ha.mul h
  rw [intervalIntegral.integral_add hi₁ hi₂] at hp
  convert hp using 1
  · rfl
  · simp only [fibreKernel]
    ring

private theorem sq_abs_average_le (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z in (0 : ℝ)..1, |f z|)^2 ≤ ∫ z in (0 : ℝ)..1, (f z)^2 := by
  let m := ∫ z in (0 : ℝ)..1, |f z|
  have he (z : ℝ) : (|f z| - m)^2 = (f z)^2 + (-(2 * m)) * |f z| + m^2 := by
    rw [sub_sq, sq_abs]
    ring
  have hnon := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (a := (0 : ℝ)) (b := 1) zero_le_one fun z => sq_nonneg (|f z| - m)
  simp_rw [he] at hnon
  have h₁ : IntervalIntegrable (fun z => (f z)^2) volume 0 1 := (hf.pow 2).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun z => (-(2 * m)) * |f z|) volume 0 1 :=
    (continuous_const.mul hf.abs).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h₁.add h₂) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnon
  norm_num [smul_eq_mul] at hnon
  change 0 ≤ (∫ z in (0 : ℝ)..1, (f z)^2) + -(2 * m * m) + m^2 at hnon
  change m^2 ≤ _
  nlinarith only [hnon]

/-- The squared output of a separated kernel is bounded by the squared input
on its fibre, with the squared supremum bounds of the two coefficients. -/
theorem fibreKernel_sq_le {a b u : ℝ → ℝ → ℝ} {x y A B : ℝ}
    (hb : Continuous (b x)) (hu : Continuous (u x))
    (haB : |a x y| ≤ A) (hbB : ∀ z ∈ Icc (0 : ℝ) 1, |b x z| ≤ B) :
    fibreKernel a b u x y ^ 2 ≤ A^2 * B^2 * ∫ z in (0 : ℝ)..1, (u x z)^2 := by
  have hA : 0 ≤ A := (abs_nonneg _).trans haB
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbB 0 ⟨le_rfl, zero_le_one⟩)
  let m := ∫ z in (0 : ℝ)..1, |u x z|
  have hmag : |∫ z in (0 : ℝ)..1, b x z * u x z| ≤ B * m := by
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hb.mul hu).abs.intervalIntegrable _ _) ((continuous_const.mul hu.abs).intervalIntegrable _ _) ?_
    intro z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hbB z hz) (abs_nonneg _)
  have hKu : |fibreKernel a b u x y| ≤ A * (B * m) := by
    rw [fibreKernel, abs_mul]
    exact mul_le_mul haB hmag (abs_nonneg _) hA
  calc
    fibreKernel a b u x y ^ 2 = |fibreKernel a b u x y| ^ 2 := (sq_abs _).symm
    _ ≤ (A * (B * m))^2 := pow_le_pow_left₀ (abs_nonneg _) hKu 2
    _ = A^2 * B^2 * m^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_abs_average_le (u x) hu) (by positivity)

end DufetelleMath.Analysis
