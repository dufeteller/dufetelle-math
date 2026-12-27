/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicEnergy

/-!
# From scalar tensor tests to a common full measure set of weak time sections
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


def tested (F : Field) (θ : ℝ → ℝ) (x : ℝ) := ∫ t, F (t,x)*θ t

theorem tested_integral (hf : Integrable F) (θ : scalarCompactTests) :
    Integrable (fun z => F z*θ z.1) ∧ Integrable (tested F θ) := by
  obtain ⟨K,hK⟩ := θ.property.2.exists_bound_of_continuous θ.property.1.continuous
  have hi : Integrable (fun z => F z*θ z.1) :=
    hf.mul_bdd (θ.property.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hK z.1)
  exact ⟨hi,hi.integral_prod_right⟩

theorem testing (hf : Integrable F) (θ φ : scalarCompactTests) :
    (∫ x, φ x • tested F θ x) = ∫ t, (∫ x, F (t,x)*φ x)*θ t := by
  obtain ⟨K,hK⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hi : Integrable (fun z => φ z.2*(F z*θ z.1)) :=
    (tested_integral hf θ).1.bdd_mul
      (φ.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => hK z.2)
  rw [← show (∫ z, φ z.2*(F z*θ z.1)) = (∫ x, φ x • tested F θ x) from by
    erw [integral_prod_symm _ hi]
    simp only [tested,smul_eq_mul,integral_const_mul]]
  erw [integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

def WeakTime (c d : ℝ) (F G : Field) :=
  ∀ᵐ x, ∀ θ : scalarCompactTests, tsupport (θ : ℝ → ℝ) ⊆ Ioo c d →
    (∫ t, G (t,x)*θ t) = -(∫ t, F (t,x)*deriv (θ : ℝ → ℝ) t)

theorem weak_time (hf : Integrable F) (hg : Integrable G)
    (h : ∀ θ φ : scalarCompactTests, tsupport (θ : ℝ → ℝ) ⊆ Ioo c d →
      (∫ t, (∫ x, G (t,x)*φ x)*θ t) =
        -(∫ t, (∫ x, F (t,x)*φ x)*deriv (θ : ℝ → ℝ) t)) :
    WeakTime c d F G := by
  refine FluxEstimates.scalar_test_common_ae_interval volume (fun z => F (z.2,z.1))
    (fun z => G (z.2,z.1)) c d hf.prod_left_ae hg.prod_left_ae ?_
  intro θ hθ
  let δ : scalarCompactTests := ⟨deriv (θ : ℝ → ℝ),θ.property.1.deriv',θ.property.2.deriv⟩
  have hi := (tested_integral hg θ).2
  have hj := (tested_integral hf δ).2
  have he : tested G θ =ᵐ[volume] -tested F δ := by
    apply ae_eq_of_integral_contDiff_smul_eq hi.locallyIntegrable hj.neg.locallyIntegrable
    intro u hu hu'
    let φ : scalarCompactTests := ⟨u,hu,hu'⟩
    change (∫ x, φ x • tested G θ x) = ∫ x, φ x • (-tested F δ) x
    simp only [Pi.neg_apply,smul_neg,integral_neg]
    rw [testing hg θ φ,testing hf δ φ]
    exact h θ φ hθ
  exact he


end InteriorFlow

end
end LSV.Calibration.CIR
