/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityDensity

/-!
# The zero-variance argument for a coordinate of the biased law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}


theorem variance_zero [IsFiniteMeasure A] {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : Measurable f) (hn : ∀ x, f x < ⊤) (hc : c ≠ ⊤)
    (h₁ : ∫⁻ x, f x ∂A = c*A univ)
    (h₂ : ∫⁻ x, f x*f x ∂A = c*∫⁻ x, f x ∂A) :
    ∀ᵐ x ∂A, f x = c := by
  have he : (∫⁻ x, f x ∂A) ≠ ⊤ := h₁ ▸ ENNReal.mul_ne_top hc (measure_ne_top A _)
  have he' : (∫⁻ x, f x*f x ∂A) ≠ ⊤ := by rw [h₂]; exact ENNReal.mul_ne_top hc he
  have hg : Measurable (fun x => f x*f x) := hf.mul hf
  have hi := integrable_toReal_of_lintegral_ne_top hf.aemeasurable he
  have hj := integrable_toReal_of_lintegral_ne_top hg.aemeasurable he'
  have hu := integral_toReal (μ := A) hf.aemeasurable (ae_of_all _ hn)
  have hv := integral_toReal (μ := A) hg.aemeasurable (ae_of_all _ fun x =>
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (hn x).ne (hn x).ne))
  let g := fun x => (f x*f x).toReal - 2*c.toReal*(f x).toReal + c.toReal^2
  have hsq (x) : g x = ((f x).toReal-c.toReal)^2 := by
    unfold g
    rw [ENNReal.toReal_mul]
    ring
  have hk : Integrable g A := (hj.sub (hi.const_mul _)).add (integrable_const _)
  have hh : (∫ x, g x ∂A) = 0 := by
    unfold g
    erw [integral_add (hj.sub (hi.const_mul _)) (integrable_const _),
      integral_sub hj (hi.const_mul _),integral_const_mul,integral_const,smul_eq_mul,hv,hu,
      h₂,h₁,ENNReal.toReal_mul,ENNReal.toReal_mul,Measure.real]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x =>
    (hsq x).symm ▸ sq_nonneg _) hk).mp hh
  filter_upwards [hz] with x hx
  have hx' : g x = 0 := hx
  rw [hsq] at hx'
  exact (ENNReal.toReal_eq_toReal_iff' (hn x).ne hc).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hx'))


end Rigidity

end
end LSV.Calibration.CIR
