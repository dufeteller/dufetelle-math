/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ContinuousDensityProbability
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# A bounded common density for two finite laws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}


def tilt (A : Measure α) (p : α → ℝ) := A.withDensity (fun x => ENNReal.ofReal (p x))

theorem tilt_integral (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) (g : α → ℝ) :
    (∫ x, g x ∂tilt A p) = ∫ x, p x*g x ∂A :=
  integral_withDensity_ofReal A p hp.aemeasurable (ae_of_all _ hn) _

theorem tilt_int (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) {g : α → ℝ} :
    Integrable g (tilt A p) ↔ Integrable (fun x => p x*g x) A := by
  rw [tilt,integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem cancel [IsFiniteMeasure A] {C : Measure α} (h : A+B = A+C) : B = C := by
  ext s
  exact (ENNReal.add_right_inj (measure_ne_top A s)).mp (congrArg (fun m : Measure α => m s) h)

theorem split (A B : Measure α) [IsFiniteMeasure A] [IsFiniteMeasure B] :
    ∃ p : α → ℝ, Measurable p ∧ (∀ x, p x ∈ Icc 0 1) ∧
      tilt (A+B) p = A ∧ tilt (A+B) (fun x => 1-p x) = B := by
  let p := fun x => min 1 (A.rnDeriv (A+B) x).toReal
  have hp : Measurable p := measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr (x) : p x ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one ENNReal.toReal_nonneg,min_le_left ..⟩
  have hl : A ≤ A+B := le_add_of_nonneg_right bot_le
  have he : tilt (A+B) p = A := by
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _
      (Measure.absolutelyContinuous_of_le hl))
    filter_upwards [Measure.rnDeriv_le_one_of_le hl,Measure.rnDeriv_lt_top A (A+B)] with x hx h'
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top (show A.rnDeriv (A+B) x ≤ 1 from hx)
    rw [ENNReal.toReal_one] at hh
    simp only [p,min_eq_right hh,ENNReal.ofReal_toReal h'.ne]
  refine ⟨p,hp,hr,he,cancel (A := A) ?_⟩
  conv_lhs => lhs; rw [← he]
  unfold tilt
  rw [← withDensity_add_left hp.ennreal_ofReal]
  convert withDensity_one (μ := A+B) using 2
  funext x
  rw [Pi.add_apply,← ENNReal.ofReal_add (hr x).1 (sub_nonneg.mpr (hr x).2)]
  simp


end Rigidity

end
end LSV.Calibration.CIR
