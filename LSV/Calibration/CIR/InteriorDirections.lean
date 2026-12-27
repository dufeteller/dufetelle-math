/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorScore
import Foundations.Analysis.PlanarWeakMollification

/-!
# Lifting both sectional weak derivatives to planar smooth tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Chain (area spanTime)
namespace InteriorFlow
variable {F G : Field} {T c d K x t r : ℝ} {m n : ℕ}


open LSV.Interval (SectionDerivative testDx testDy integrable_test)

theorem WeakTime.planar (h : WeakTime c d F G) (hf : Integrable F) (hg : Integrable G)
    (φ : smoothCompactTests)
    (hs : ∀ x, tsupport (scalarTestSection φ x : ℝ → ℝ) ⊆ Ioo c d) :
    (∫ z, G z*φ z) = -(∫ z, F z*smoothTestDerivative (1,0) φ z) := by
  change (∫ z, G z*φ z) = -(∫ z, F z*testDx φ z)
  erw [integral_prod_symm _ (integrable_test hg φ),
    integral_prod_symm _ (integrable_test hf (testDx φ)),← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  have he := hx (scalarTestSection φ x) (hs x)
  simp_rw [scalarTestSection_derivative] at he
  exact he

def WeakPrice (F G : Field) :=
  ∀ᵐ t : ℝ, SectionDerivative univ (fun x => F (t,x)) (fun x => G (t,x))

theorem WeakPrice.planar (h : WeakPrice F G) (hf : Integrable F) (hg : Integrable G)
    (φ : smoothCompactTests) :
    (∫ z, G z*φ z) = -(∫ z, F z*smoothTestDerivative (0,1) φ z) := by
  change (∫ z, G z*φ z) = -(∫ z, F z*testDy φ z)
  erw [integral_prod _ (integrable_test hg φ),
    integral_prod _ (integrable_test hf (testDy φ)),← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  let ψ := fun x => φ (t,x)
  have hc : ContDiff ℝ ∞ ψ := φ.property.1.comp (contDiff_const.prodMk contDiff_id)
  have hk : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (φ.property.2.image continuous_snd)
    exact fun x hx => ⟨(t,x),subset_tsupport _ hx,rfl⟩
  have he : deriv ψ = fun x => testDy φ (t,x) :=
    funext fun x => (LSV.Interval.testDy_spec φ t x).deriv
  have hh := ((LSV.Interval.sectionDerivative_univ_iff _ _).mp ht).2.2 ψ hc hk
  rw [he] at hh
  exact hh

theorem WeakPrice.derivative (h : WeakPrice F G) (hf : Integrable F) (hg : Integrable G)
    (n : ℕ) (z : ℝ × ℝ) :
    price (lsvMollify n F) z = lsvMollify n G z :=
  weak_derivative_mollify F G hf (0,1) (h.planar hf hg) n z


end InteriorFlow

end
end LSV.Calibration.CIR
