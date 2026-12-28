/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalGeneratorTest
import LSV.PlanarGenerator

/-! The physical CIR generator as a Borel planar coefficient field. -/

open MeasureTheory LSV

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

local notation "State" => (ℝ × ℝ)
local notation "Field" => (ℝ → ℝ → ℝ)

/-- Only the scalar coefficients multiplying the factor are bounded.
The drift and covariance of the process itself can grow linearly. -/
def IsCIRBoundedField (A C : Field) : Prop :=
  Measurable (fun z : ℝ × ℝ => A z.1 z.2) ∧ Measurable (fun z : ℝ × ℝ => C z.1 z.2) ∧
  (∃ M : ℝ, ∀ t x, |A t x| ≤ M) ∧ ∃ N : ℝ, ∀ t x, |C t x| ≤ N

variable (ν rate ξ : ℝ) {A C : Field}

/-- Drift and covariance on the plane for the physical compact-test problem. -/
noncomputable def cirPlanarField (h : IsCIRBoundedField A C) : PlanarCoefficientField where
  drift := ![fun z => -(rate*z.2.2/ν)*(A z.1 z.2.1/2), fun z => ξ^2/2*(ν-rate*z.2.2)]
  covariance := ![fun z => rate*z.2.2/ν*A z.1 z.2.1, fun z => C z.1 z.2.1*z.2.2,
    fun z => ξ^2*z.2.2]
  drift_measurable := by
    have hm : Measurable (fun z : ℝ × State => A z.1 z.2.1) :=
      h.1.comp (measurable_fst.prodMk measurable_snd.fst)
    intro i
    fin_cases i
    · exact (((measurable_const.mul measurable_snd.snd).div_const ν).neg).mul (hm.div_const 2)
    · exact measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_snd.snd))
  covariance_measurable := by
    have hm : Measurable (fun z : ℝ × State => A z.1 z.2.1) :=
      h.1.comp (measurable_fst.prodMk measurable_snd.fst)
    have hc : Measurable (fun z : ℝ × State => C z.1 z.2.1) :=
      h.2.1.comp (measurable_fst.prodMk measurable_snd.fst)
    intro i
    fin_cases i
    · exact ((measurable_const.mul measurable_snd.snd).div_const ν).mul hm
    · exact hc.mul measurable_snd.snd
    · exact measurable_const.mul measurable_snd.snd

theorem cirPlanarField_generator (h : IsCIRBoundedField A C) (φ : State → ℝ) (t : ℝ) (z : State) :
    (cirPlanarField ν rate ξ h).generator φ (t,z) =
      cirPhysicalSpatialGenerator ν rate ξ (A t) (C t) φ z := by
  rw [PlanarCoefficientField.generator_formula]
  change -(rate*z.2/ν)*(A t z.1/2)*cirPricePartial φ z +
    ξ^2/2*(ν-rate*z.2)*cirFactorPartial φ z +
    rate*z.2/ν*A t z.1*cirPricePartial (cirPricePartial φ) z/2 +
    C t z.1*z.2*cirFactorPartial (cirPricePartial φ) z +
    ξ^2*z.2*cirFactorPartial (cirFactorPartial φ) z/2 = _
  unfold cirPhysicalSpatialGenerator
  ring

/-- On compact tests the unbounded factor drops out of the uniform estimate.
Use the affine dependence on the two bounded coefficients. -/
theorem cirPlanarField_generator_bound (h : IsCIRBoundedField A C)
    {φ : State → ℝ} (hf : IsCIRGeneratorTest φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖(cirPlanarField ν rate ξ h).generator φ z‖ ≤ K := by
  let G (a c : ℝ) := cirPhysicalSpatialGenerator ν rate ξ (fun _ => a) (fun _ => c) φ
  have H (a c : ℝ) : ∃ K : ℝ, ∀ z, ‖G a c z‖ ≤ K := by
    have hp := hf.generator ν rate ξ (continuous_const (y := a)) (continuous_const (y := c))
    exact hp.2.exists_bound_of_continuous hp.1
  obtain ⟨K,hK⟩ := H 0 0
  obtain ⟨L,hL⟩ := H 1 0
  obtain ⟨J,hJ⟩ := H 0 1
  obtain ⟨M,hM⟩ := h.2.2.1
  obtain ⟨N,hN⟩ := h.2.2.2
  have h₀ := (norm_nonneg _).trans (hK 0)
  have h₁ := (norm_nonneg _).trans (hL 0)
  have h₂ := (norm_nonneg _).trans (hJ 0)
  have h₃ := (abs_nonneg _).trans (hM 0 0)
  have h₄ := (abs_nonneg _).trans (hN 0 0)
  refine ⟨K + M*(L+K) + N*(J+K),by positivity,?_⟩
  rintro ⟨t,z⟩
  have he : (cirPlanarField ν rate ξ h).generator φ (t,z) =
      G 0 0 z + A t z.1*(G 1 0 z-G 0 0 z) + C t z.1*(G 0 1 z-G 0 0 z) := by
    rw [cirPlanarField_generator]
    unfold G cirPhysicalSpatialGenerator
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (hK z) ?_)) ?_)
  · rw [norm_mul, Real.norm_eq_abs (A t _)]
    exact mul_le_mul (hM t _) ((norm_sub_le ..).trans (add_le_add (hL z) (hK z))) (norm_nonneg _) h₃
  · rw [norm_mul, Real.norm_eq_abs (C t _)]
    exact mul_le_mul (hN t _) ((norm_sub_le ..).trans (add_le_add (hJ z) (hK z))) (norm_nonneg _) h₄

end DufetelleMath.MathematicalFinance
