/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import Foundations.MeasureTheory.ProductFiberDensity

/-! Gaussian transport densities for an individual fixing and one appended fixing. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The transported standard Gaussian has the stated density as a measure
identity, so it can be used as a transition law in a sequence of cells. -/
theorem map_gaussian_terminal_transport (F : ℝ ≃o ℝ) (J : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt F (J x) x) (hJ : ∀ x, 0 < J x) :
    (gaussianReal 0 1).map F =
      volume.withDensity (fun y => ENNReal.ofReal (gaussianTransportDensity (F.symm y) (J (F.symm y)))) := by
  let p := fun y => ENNReal.ofReal (gaussianTransportDensity (F.symm y) (J (F.symm y)))
  have hm : Measurable F :=
    (continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)).measurable
  ext s hs
  rw [Measure.map_apply hm hs,gaussianReal_apply _ one_ne_zero,withDensity_apply _ hs]
  change (∫⁻ x in F ⁻¹' s,gaussianPDF 0 1 x) = ∫⁻ y in s,p y
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (hm hs)
    (fun x _ => (hF x).hasDerivWithinAt) F.injective.injOn p
  rw [image_preimage_eq s F.surjective] at h
  rw [h]
  apply lintegral_congr
  intro x
  simp only [p,gaussianPDF_def,gaussianTransportDensity,F.symm_apply_apply,abs_of_pos (hJ x)]
  rw [← ENNReal.ofReal_mul (hJ x).le, mul_comm (J x), div_mul_cancel₀ _ (hJ x).ne']

/-- Appending a monotone Gaussian transport to a state preserves the
previous state and multiplies its density by the cell transition density. -/
theorem map_gaussian_terminal_transport_step
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F : X → ℝ ≃o ℝ) (J : X → ℝ → ℝ)
    (hF : ∀ x z, HasDerivAt (F x) (J x z) z) (hJ : ∀ x z, 0 < J x z)
    (hm : Measurable (fun z : X × ℝ => F z.1 z.2))
    (p : X × ℝ → ℝ≥0∞)
    (hp : ∀ x y, p (x,y) = ENNReal.ofReal
      (gaussianTransportDensity ((F x).symm y) (J x ((F x).symm y))))
    (hpm : Measurable p) :
    (μ.prod (gaussianReal 0 1)).map (fun z : X × ℝ => (z.1,F z.1 z.2)) =
      (μ.prod volume).withDensity p := by
  apply DufetelleMath.MeasureTheory.map_prod_withDensity_of_fiber_maps μ (gaussianReal 0 1)
    volume (fun x z => F x z) hm p hpm
  intro x
  rw [map_gaussian_terminal_transport (F x) (J x) (hF x) (hJ x)]
  congr 1
  funext y
  exact (hp x y).symm

/-- Starting from a density, appending one terminal fixing yields the
product of the old density and its state-dependent transition density. -/
theorem map_gaussian_terminal_transport_step_withDensity
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (g : X → ℝ≥0∞) (hg : Measurable g)
    (F : X → ℝ ≃o ℝ) (J : X → ℝ → ℝ)
    (hF : ∀ x z, HasDerivAt (F x) (J x z) z) (hJ : ∀ x z, 0 < J x z)
    (hm : Measurable (fun z : X × ℝ => F z.1 z.2))
    (p : X × ℝ → ℝ≥0∞)
    (hp : ∀ x y, p (x,y) = ENNReal.ofReal
      (gaussianTransportDensity ((F x).symm y) (J x ((F x).symm y))))
    (hpm : Measurable p) :
    ((μ.withDensity g).prod (gaussianReal 0 1)).map (fun z : X × ℝ => (z.1,F z.1 z.2)) =
      (μ.prod volume).withDensity (fun z => g z.1*p z) := by
  rw [map_gaussian_terminal_transport_step (μ.withDensity g) F J hF hJ hm p hp hpm,
    prod_withDensity_left hg,← withDensity_mul]
  · rfl
  · exact hg.comp measurable_fst
  · exact hpm

end DufetelleMath.MathematicalFinance
