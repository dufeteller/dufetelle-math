/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedEnvelopeGrowth
import DufetelleMath.MathematicalFinance.CIRFourthGeneratorBound
import DufetelleMath.MathematicalFinance.CIRPerturbedJetBound

/-! Generator estimates under measurable perturbations and event restrictions. -/

open MeasureTheory Set
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open private fourth_derivative_bounds fourth_young from DufetelleMath.MathematicalFinance.CIRFourthGeneratorBound

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
variable {ν rate T ξ α : ℝ} {c : ℝ → ℝ → ℝ} {n : ℕ}
variable {e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n}
    {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)

private theorem bounded_test {f : State → ℝ} (hf : IsCIRGeneratorTest f) :
    IsCIRBoundedMultiplier f := by
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact ⟨hf.1.continuous.measurable,B,(norm_nonneg _).trans (hB 0),hB⟩

/-- Integrability only needs a first moment of the factor under the finite measure. -/
theorem cirPerturbedGenerator_integrable (ν rate α ξ : ℝ)
    (e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n)
    (hc₀ : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p)
    (t : Θ) {μ : Measure State} [IsFiniteMeasure μ] (hi : Integrable Prod.snd μ)
    {f : State → ℝ} (hf : IsCIRGeneratorTest f) :
    Integrable (cirPerturbedSpatialGenerator ν rate α ξ c w p e t f) μ := by
  obtain ⟨_,hb,hv,hx,hy⟩ := hasIntegrableCIRPerturbedCoefficients ν rate α ξ c w p
    (cirFactorDirectionB e.1) (cirFactorDirectionE e.1) (cirJointVarianceValue e.2.1)
    (cirJointVarianceValue e.2.2) (fun z : State => (t,z)) (measurable_const.prodMk measurable_id)
    hi hc₀ hw hp₀ (isCIRBoundedMultiplier_factorDirectionB e.1)
    (isCIRBoundedMultiplier_factorDirectionE e.1) (isCIRBoundedMultiplier_jointDirection e.2.1)
    (isCIRBoundedMultiplier_jointDirection e.2.2)
  have hdiff : IsCIRBoundedMultiplier (fun z => cirPricePartial (cirPricePartial f) z - cirPricePartial f z) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using (bounded_test hf.price.price).add
      ((IsCIRBoundedMultiplier.const (-1)).mul (bounded_test hf.price))
  exact (((hdiff.mul_integrable (hv.div_const 2)).add
    ((bounded_test hf.price.factor).mul_integrable hx)).add
      ((bounded_test hf.factor).mul_integrable hb)).add
        ((bounded_test hf.factor.factor).mul_integrable (hy.div_const 2))

/-- Uniform in the centering and the test for the full marked generator. -/
theorem exists_cirPerturbedFourthGeneratorBound (ν rate α ξ M : ℝ)
    (e : cirFactorDirections T × cirJointVarianceDirections T n × cirJointVarianceDirections T n)
    (hc₀ : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp₀ : IsCIRBoundedMultiplier p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × ℝ → ℝ), IsCIRGeneratorTest f →
      (∀ z, |cirPricePartial f z| ≤ M ∧ |cirFactorPartial f z| ≤ M ∧
        |cirPricePartial (cirPricePartial f) z| ≤ M ∧
        |cirFactorPartial (cirPricePartial f) z| ≤ M ∧
        |cirFactorPartial (cirFactorPartial f) z| ≤ M) →
      ∀ a : ℝ, IsCIRGeneratorTest (fun z => (f z-a)^4-a^4) ∧
        ∀ (t : Θ) (h : ℝ), 0 < h → h ≤ T → ∀ z,
          cirPerturbedSpatialGenerator ν rate α ξ c w p e t (fun z => (f z-a)^4-a^4) z ≤
            (f z-a)^4 / (2*h) + K*h*(1+|z.2|)^4 := by
  obtain ⟨B, -, hB⟩ := exists_cirPerturbedEnvelopeGrowth ν rate α ξ e hc₀ hw hp₀
  obtain ⟨K, hK, hk⟩ := fourth_young B M T
  refine ⟨K, hK, ?_⟩
  intro f hf hm a
  refine ⟨hf.centered_fourth a, ?_⟩
  intro t h hh ht z
  obtain ⟨hx,hxx,hxy,hy,hyy⟩ := fourth_derivative_bounds hf z (hm z) a
  have hM := (abs_nonneg _).trans (hm z).1
  let L := 12*|f z-a|^2*M*M + 4*|f z-a|^3*M
  have hg : ‖cirPerturbedSpatialGenerator ν rate α ξ c w p e t (fun z => (f z-a)^4-a^4) z‖ ≤
      cirPerturbedGeneratorEnvelope ν rate α ξ c w p e t z * L :=
    cirPerturbedJet_bound _ _ _ _ hx hxx hxy hy hyy
  rw [Real.norm_eq_abs] at hg
  exact (le_abs_self _).trans (hg.trans ((mul_le_mul_of_nonneg_right (hB t z)
    (by unfold L; positivity : 0 ≤ L)).trans (hk (f z-a) z.2 h hh ht)))

end DufetelleMath.MathematicalFinance
