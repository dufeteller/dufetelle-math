/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.BoundedRealLpMultiplier
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Testing a terminal integration functional against a bounded event probability. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A measurable weight in the unit interval acts on a terminal L² functional
by multiplication and integrates against each nonnegative tilted measure. -/
theorem exists_eventL2_of_terminal {α : Type*} [MeasurableSpace α] {μ Q : Measure α}
    (hac : Q ≪ μ) (L : Lp ℝ 2 μ →L[ℝ] ℝ)
    (hl : ∀ v : Lp ℝ 2 μ, Integrable (fun z => v z) Q ∧ L v = ∫ z, v z ∂Q)
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    ∃ M : Lp ℝ 2 μ →L[ℝ] ℝ,
      (∀ v : Lp ℝ 2 μ, (∀ᵐ a ∂μ, 0 ≤ v a) → 0 ≤ M v ∧
        (∫⁻ z, ENNReal.ofReal (f z) ∂Q.withDensity (fun z => ENNReal.ofReal (v z))) =
          ENNReal.ofReal (M v)) ∧
      ∀ v : Lp ℝ 2 μ, M v = ∫ z, f z * v z ∂Q := by
  have hB : ∀ᵐ z ∂μ, ‖f z‖ ≤ 1 :=
    ae_of_all _ fun z => (Real.norm_of_nonneg (hb z).1).trans_le (hb z).2
  let B := boundedRealLpMultiplier (p := 2) hf.aestronglyMeasurable hB
  have hprod (v : Lp ℝ 2 μ) : B v =ᵐ[Q] fun z => f z * v z :=
    hac.ae_eq (boundedRealLpMultiplier_ae hf.aestronglyMeasurable hB v)
  have he (v : Lp ℝ 2 μ) : L.comp B v = ∫ z, f z * v z ∂Q :=
    (hl (B v)).2.trans (integral_congr_ae (hprod v))
  refine ⟨L.comp B,?_,he⟩
  intro v hv
  have hi := (hl (B v)).1.congr (hprod v)
  have hp : 0 ≤ᵐ[Q] fun z => f z * v z :=
    (hv.filter_mono hac.ae_le).mono fun z hz => mul_nonneg (hb z).1 hz
  rw [he v]
  refine ⟨integral_nonneg_of_ae hp,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hp,
    lintegral_withDensity_eq_lintegral_mul Q (Lp.stronglyMeasurable v).measurable.ennreal_ofReal
      hf.ennreal_ofReal]
  exact lintegral_congr_ae (ae_of_all _ fun z => by
    simp only [Pi.mul_apply,ENNReal.ofReal_mul (hb z).1,mul_comm])

end DufetelleMath.MeasureTheory
