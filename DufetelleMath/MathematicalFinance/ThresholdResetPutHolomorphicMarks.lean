/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DominatedHolomorphicIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Dominated integration of analytic reset-put mark prices on a complex market line. -/

open Filter MeasureTheory Metric Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The paper's square-root polynomial times exponential envelope is integrable on the reset layers. -/
theorem integrableOn_thresholdResetPutMarkEnvelope {a : ℝ} (ha : 0 < a) (B : ℝ) :
    IntegrableOn (fun u : ℝ => Real.sqrt (1 + |u|) * Real.exp (a*u)) (Iic B) := by
  let g (u : ℝ) := Real.sqrt (1 + |u|) * Real.exp (a*u)
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop
  let C := max 1 (2/a)
  have hC₀ : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have ha₂ : 0 < a/2 := div_pos ha zero_lt_two
  have hLower : IntegrableOn g (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic ha₂ 0).const_mul C).mono' hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Iic (0 : ℝ)) measurableSet_Iic] with u hu
    have hu₀ : u ≤ 0 := hu
    have he : (2/a)*(a/2*|u|) = |u| := by field_simp [ha.ne']
    have hb : |u| ≤ C*(a/2*|u|) := he.ge.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (2/a)) (mul_nonneg ha₂.le (abs_nonneg u)))
    have hS : Real.sqrt (1 + |u|) ≤ 1 + |u| := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith [abs_nonneg u]))
    have h : Real.sqrt (1 + |u|) ≤ C*Real.exp (a/2*|u|) := by
      calc
        _ ≤ 1 + |u| := hS
        _ ≤ C*(1 + a/2*|u|) := by rw [mul_add,mul_one]; exact add_le_add (le_max_left _ _) hb
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (a/2*|u|)) hC₀
    calc
      ‖g u‖ = Real.sqrt (1 + |u|)*Real.exp (a*u) :=
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      _ ≤ C*Real.exp (a/2*|u|)*Real.exp (a*u) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = C*Real.exp (a/2*u) := by
        rw [mul_assoc,← Real.exp_add,abs_of_nonpos hu₀]
        congr 2
        ring
  have hUpper : IntegrableOn g (Icc 0 B) := hg.continuousOn.integrableOn_compact isCompact_Icc
  refine (hLower.union hUpper).mono_set fun u hu => ?_
  by_cases hu₀ : u ≤ 0
  · exact Or.inl hu₀
  · exact Or.inr ⟨le_of_not_ge hu₀,hu⟩

/-- A common reset-layer envelope allows holomorphic pricing after integration of the marks. -/
theorem analyticOnNhd_integral_thresholdResetPutMarkPrices {a : ℝ} (ha : 0 < a) (B : ℝ)
    {c : ℂ} {R K : ℝ} {F : ℂ → ℝ → ℂ}
    (hMeas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict (Iic B)))
    (hDiff : ∀ᵐ u ∂(volume.restrict (Iic B)), DifferentiableOn ℂ (F · u) (ball c R))
    (hBound : ∀ᵐ u ∂(volume.restrict (Iic B)), ∀ z ∈ ball c R,
      ‖F z u‖ ≤ K*(Real.sqrt (1 + |u|)*Real.exp (a*u))) :
    AnalyticOnNhd ℂ (fun z => ∫ u in Iic B, F z u) (ball c R) :=
  analyticOnNhd_integral_of_dominated_ball hMeas hDiff
    ((integrableOn_thresholdResetPutMarkEnvelope ha B).const_mul K) hBound

end DufetelleMath.MathematicalFinance
