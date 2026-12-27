/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.NonnegativeProductFibreBound
import LSV.ScalarWeakBridge

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {B : Type*} [MeasurableSpace B] (κ : Measure B) [SFinite κ]

-- Integrate a bound on actual 1D differences: f itself may have infinite mass.
-- The scalar estimate is supplied by ScalarTranslation.lean after compilation.
theorem fibre_translation_L1 (f D : B×ℝ → ℝ) (s : ℝ)
    (hDm : Integrable D (κ.prod volume))
    (he : AEStronglyMeasurable (fun w : B×ℝ => f (w.1,w.2+s)-f w) (κ.prod volume))
    (hs : ∀ᵐ b ∂κ, Integrable (fun x => f (b,x)) volume ∧
      (∫ x, |f (b,x+s)-f (b,x)|) ≤ |s| *(∫ x, |D (b,x)|)) :
    Integrable (fun w : B×ℝ => f (w.1,w.2+s)-f w) (κ.prod volume) ∧
      (∫ w : B×ℝ, |f (w.1,w.2+s)-f w| ∂κ.prod volume) ≤
        |s| *(∫ w, |D w| ∂κ.prod volume) := by
  let E : B×ℝ → ℝ := fun w => f (w.1,w.2+s)-f w
  let G : B → ℝ := fun b => |s| *(∫ x, |D (b,x)|)
  have hG : Integrable G κ := hDm.abs.integral_prod_left.const_mul _
  have hh := LSV.integrable_nonnegative_prod_of_fibre_bound κ volume
    (fun w => |E w|) G (by simpa only [Real.norm_eq_abs] using he.norm)
    (ae_of_all _ (fun _ => abs_nonneg _)) hG (by
      filter_upwards [hs] with b hb
      exact ⟨((hb.1.comp_add_right s).sub hb.1).abs,hb.2⟩)
  refine ⟨hh.1.mono' he (ae_of_all _ (fun w => by simp [E, Real.norm_eq_abs])), ?_⟩
  calc
    (∫ w : B×ℝ, |f (w.1,w.2+s)-f w| ∂κ.prod volume) ≤ ∫ b, G b ∂κ := hh.2
    _ = |s| *(∫ w, |D w| ∂κ.prod volume) := by
      simp only [G, integral_const_mul]
      rw [← integral_prod _ hDm.abs]

-- For the weighted numerator, actual scalar weak identities follow from
-- multiplication by the (finite) parameterwise constant v(b).
theorem scalar_weak_const_mul (f D : ℝ → ℝ) (c : ℝ)
    (hf : Integrable f volume) (hD : Integrable D volume)
    (hw : LSV.HasWeakScalarDerivative f D) :
    LSV.HasWeakScalarDerivative (fun x => c*f x) (fun x => c*D x) := by
  refine ⟨(hf.const_mul c).locallyIntegrable,(hD.const_mul c).locallyIntegrable,?_⟩
  intro β
  simp only [mul_assoc, integral_const_mul]
  rw [hw.2.2 β, mul_neg]

end
end LSV.FluxEstimates
