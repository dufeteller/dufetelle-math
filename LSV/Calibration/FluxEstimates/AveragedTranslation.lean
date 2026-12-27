/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.NonnegativeProductFibreBound

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

-- Generic Fubini error bridge: integrate signed differences, never the
-- unnormalized original field over the full parameter space.
theorem averaged_difference_L1 (e : X×Y → ℝ) (G : X → ℝ)
    (hem : AEStronglyMeasurable e (μ.prod ν)) (hG : Integrable G μ)
    (h : ∀ᵐ x ∂μ, Integrable (fun y => e (x,y)) ν ∧
      (∫ y, |e (x,y)| ∂ν) ≤ G x) :
    Integrable e (μ.prod ν) ∧
    Integrable (fun y => ∫ x, e (x,y) ∂μ) ν ∧
    (∫ y, |∫ x, e (x,y) ∂μ| ∂ν) ≤ ∫ x, G x ∂μ := by
  have hAbs := LSV.integrable_nonnegative_prod_of_fibre_bound μ ν
    (fun z => |e z|) G (by simpa only [Real.norm_eq_abs] using hem.norm)
    (ae_of_all _ (fun _ => abs_nonneg _)) hG
    (h.mono (fun _ hx => ⟨hx.1.abs,hx.2⟩))
  have hi : Integrable e (μ.prod ν) :=
    hAbs.1.mono' hem (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]))
  refine ⟨hi, hi.integral_prod_right, ?_⟩
  calc
    (∫ y, |∫ x, e (x,y) ∂μ| ∂ν) ≤ ∫ y, ∫ x, |e (x,y)| ∂μ ∂ν := by
      apply integral_mono_ae hi.integral_prod_right.abs hi.abs.integral_prod_right
      exact ae_of_all _ (fun y => by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ) (fun x => e (x,y))))
    _ = ∫ z, |e z| ∂μ.prod ν := (integral_prod_symm _ hi.abs).symm
    _ ≤ ∫ x, G x ∂μ := hAbs.2

-- κ is the actual kernel measure K_h(z) dz, built by the caller.
-- Y here may be the full space-time cylinder, even when f is not globally L1.
theorem kernel_difference_bound (κ : Measure ℝ) [SFinite κ]
    (e : ℝ×Y → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (he : AEStronglyMeasurable e (κ.prod ν))
    (hm : Integrable (fun z : ℝ => |z|) κ)
    (hs : ∀ᵐ z ∂κ, Integrable (fun y => e (z,y)) ν ∧
      (∫ y, |e (z,y)| ∂ν) ≤ |z| *C) :
    Integrable e (κ.prod ν) ∧
    Integrable (fun y => ∫ z, e (z,y) ∂κ) ν ∧
    (∫ y, |∫ z, e (z,y) ∂κ| ∂ν) ≤ (∫ z, |z| ∂κ)*C := by
  have hh := averaged_difference_L1 κ ν e (fun z => |z| *C) (he)
    (hm.mul_const C) hs
  simpa only [integral_mul_const] using hh

-- Convert an actual signed convolution difference into the averaged difference.
-- Per-fibre integrability is enough; no global Integrable f premise.
theorem probability_kernel_difference (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (g : ℝ → ℝ) (c : ℝ) (hg : Integrable g κ) :
    (∫ z, g z ∂κ)-c = ∫ z, g z-c ∂κ := by
  rw [integral_sub hg (integrable_const c), integral_const, probReal_univ, one_smul]

end
end LSV.FluxEstimates
