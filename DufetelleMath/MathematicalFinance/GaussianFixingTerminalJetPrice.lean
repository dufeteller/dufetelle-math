/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SmoothGaussianFixingUniformPrice
import DufetelleMath.MathematicalFinance.GaussianTerminalSmoothScores
import DufetelleMath.MathematicalFinance.GaussianFixingsRecursiveIdentification
import Foundations.MeasureTheory.MeasurableParameterDerivative

/-! Borel price remainders directly from the ordered jets of the conditional cells. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- Uniform envelopes for the actual terminal jets of conditional
Gaussian cells certify the Borel price remainder on the fixing grid. -/
theorem abs_smooth_gaussian_fixing_price_taylor_of_terminal_jet_envelopes_with_background_family
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : K → Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) (hZ : Measurable Z) (hInd : ∀ k, IndepFun (ξ k) Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    (d : K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ)
    (hd : ∀ k, MemLp (d k) 4 μ) (κ : K → ℝ) {C : ℝ} (hC₀ : 0 ≤ C)
    (hSize : ∀ (k : K × ↥(Icc (0 : ℝ) 1)), lpNorm (d k) 4 μ ≤ C*κ k.1)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let T := ↥(Icc (0 : ℝ) 1)
    let Y := fun k t w => (ξ k w,gaussianTerminalFixings (F k t (ξ k w)) n (Z w))
    let f := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      F k.1 z.1 (ξ k.1 w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let jac := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      J k.1 z.1 (ξ k.1 w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let dh := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((1 : ℝ),0)
    let dg := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((0 : ℝ),1)
    let pt := fun (i : Fin n) (k : K × T) w => (k.2.val,Z w i)
    let i₀ := fun i k w => (jac i k w (pt i k w))⁻¹
    let j₁ := fun i k w => dg (jac i k w) (pt i k w)
    let j₂ := fun i k w => dg (dg (jac i k w)) (pt i k w)
    let P := fun i k w => dh (f i k w) (pt i k w)
    let P₁ := fun i k w => dh (jac i k w) (pt i k w)
    let P₂ := fun i k w => dh (dg (jac i k w)) (pt i k w)
    let Q := fun i k w => dh (dh (f i k w)) (pt i k w)
    let R := fun i k w => dh (dh (jac i k w)) (pt i k w)
    (∀ i, UniformFiniteMomentEnvelope μ 1 (i₀ i) ∧ UniformFiniteMomentEnvelope μ 1 (j₁ i) ∧
      UniformFiniteMomentEnvelope μ 1 (j₂ i) ∧ UniformFiniteMomentEnvelope μ d (P i) ∧
      UniformFiniteMomentEnvelope μ d (P₁ i) ∧ UniformFiniteMomentEnvelope μ d (P₂ i) ∧
      UniformFiniteMomentEnvelope μ (d*d) (Q i) ∧ UniformFiniteMomentEnvelope μ (d*d) (R i)) →
    let t₀ : T := ⟨0,le_rfl,by norm_num⟩
    let weights := fun k w => ∑ i,gaussianIntegrationByPartsWeight (Z w i) (P i (k,t₀) w*i₀ i (k,t₀) w)
      (P₁ i (k,t₀) w*i₀ i (k,t₀) w-P i (k,t₀) w*j₁ i (k,t₀) w*(i₀ i (k,t₀) w)^2)
    ∃ L ≥ 0, ∃ M ≥ 0, ∀ k,
      Integrable (weights k) μ ∧ (∫ w,|weights k w| ∂μ) ≤ L*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*weights k w ∂μ)| ≤ B*M*(κ k)^2/2 := by
  intro T Y f jac dh dg pt i₀ j₁ j₂ P P₁ P₂ Q R hEnv t₀ weights
  let density := fun (k : K) t e j (x : (Fin j → ℝ) × ℝ) =>
    gaussianTransportDensity ((F k t e j x.1).symm x.2) (J k t e j x.1 ((F k t e j x.1).symm x.2))
  let I := fun i (v v' : K × T → Ω → ℝ) k w => gaussianIntegrationByPartsWeight (Z w i) (v k w) (v' k w)
  let s := fun i => I i (P i*i₀ i) (P₁ i*i₀ i-P i*j₁ i*(i₀ i)^2)
  let y := fun i => P i*P i*i₀ i
  let y₁ := fun i => (P₁ i*P i+P i*P₁ i)*i₀ i-P i*P i*j₁ i*(i₀ i)^2
  let y₂ := fun i => (P₂ i*P i+2*P₁ i*P₁ i+P i*P₂ i)*i₀ i-
    2*(P₁ i*P i+P i*P₁ i)*j₁ i*(i₀ i)^2-P i*P i*j₂ i*(i₀ i)^2+2*(P i*P i)*(j₁ i)^2*(i₀ i)^3
  let flux := fun i => Q i+I i (y i) (y₁ i)
  let flux₁ := fun i => R i+y i+I i (y₁ i) (y₂ i)
  let r := fun i => I i (flux i*i₀ i) (flux₁ i*i₀ i-flux i*j₁ i*(i₀ i)^2)
  have hG (i : Fin n) : HasLaw (fun w => Z w i) (gaussianReal 0 1) μ := by
    refine ⟨((measurable_pi_apply i).comp hZ).aemeasurable,?_⟩
    rw [show (fun w => Z w i) = (fun g : Fin n → ℝ => g i) ∘ Z from rfl,
      ← Measure.map_map (measurable_pi_apply i) hZ,hLaw]
    exact (measurePreserving_eval (μ := fun (_ : Fin n) => gaussianReal 0 1) i).map_eq
  have hScore (i : Fin n) : UniformFiniteMomentEnvelope μ d (s i) ∧
      UniformFiniteMomentEnvelope μ (d*d) (r i) := by
    obtain ⟨hi,hj₁,hj₂,hP,hP₁,hP₂,hQ,hR⟩ := hEnv i
    have h := gaussian_mixed_score_uniform_directional_envelope μ (fun w => Z w i) d d (i₀ i) (j₁ i) (j₂ i)
      (P i) (P₁ i) (P₂ i) (P i) (P₁ i) (P₂ i) (Q i) (R i) (hG i) hi hj₁ hj₂ hP hP₁ hP₂ hP hP₁ hP₂ hQ hR
    exact ⟨h.1,h.2.2⟩
  have hd₂ (k : K × T) : MemLp (d k) 2 μ := (hd k).mono_exponent (by norm_num)
  have hSize₂ (k : K × T) : lpNorm (d k) 2 μ ≤ C*κ k.1 := by
    refine le_trans ?_ (hSize k)
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hd k).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have h := abs_smooth_gaussian_fixing_price_taylor_on_segment_with_background_family
    μ n ξ Z hξ hZ hInd hLaw F J hF hJ hm hC density (fun _ _ _ _ _ _ => rfl) d d s r
    (fun i => (hScore i).1) (fun i => (hScore i).1) (fun i => (hScore i).2)
    hd₂ hd κ hC₀ hSize₂ hSize hPay hB₀ hB (by
      intro k θ
      refine ae_of_all _ (fun w i => ?_)
      let seen := fun j : Fin i.val => (Y k θ.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩
      let CellF := fun v => F k v (ξ k w) i.val seen
      let CellJ := fun v => J k v (ξ k w) i.val seen
      let z := Z w i
      have h := smooth_gaussian_density_relative_derivs_at_forward CellF CellJ
        (hC k (ξ k w) i.val seen) (fun v => hF k v (ξ k w) i.val seen) (fun v => hJ k v (ξ k w) i.val seen) θ.val z
      have hFix : (Y k θ.val w).2 i = CellF θ.val z :=
        gaussianTerminalFixings_apply_eq (F k θ.val (ξ k w)) n (Z w) i
      let ρ := fun v => density k v (ξ k w) i.val (seen,(Y k θ.val w).2 i)
      change s i (k,θ) w = deriv ρ θ.val/ρ θ.val ∧ r i (k,θ) w = deriv (deriv ρ) θ.val/ρ θ.val
      have he : ρ = fun v => gaussianTransportDensity ((CellF v).symm (CellF θ.val z))
          (CellJ v ((CellF v).symm (CellF θ.val z))) := by
        funext v
        dsimp only [ρ,density,CellF,CellJ]
        rw [show (Y k θ.val w).2 i = F k θ.val (ξ k w) i.val seen z from hFix]
      rw [he]
      exact ⟨h.1.symm,h.2.symm⟩)
  exact h

/-- Uniform envelopes for the actual terminal jets of conditional
Gaussian cells certify the Borel price remainder on the fixing grid. -/
theorem abs_smooth_gaussian_fixing_price_taylor_of_terminal_jet_envelopes
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    (d : K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ)
    (hd : ∀ k, MemLp (d k) 4 μ) (κ : K → ℝ) {C : ℝ} (hC₀ : 0 ≤ C)
    (hSize : ∀ (k : K × ↥(Icc (0 : ℝ) 1)), lpNorm (d k) 4 μ ≤ C*κ k.1)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let T := ↥(Icc (0 : ℝ) 1)
    let Y := fun k t w => (ξ w,gaussianTerminalFixings (F k t (ξ w)) n (Z w))
    let f := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      F k.1 z.1 (ξ w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let jac := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      J k.1 z.1 (ξ w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let dh := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((1 : ℝ),0)
    let dg := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((0 : ℝ),1)
    let pt := fun (i : Fin n) (k : K × T) w => (k.2.val,Z w i)
    let i₀ := fun i k w => (jac i k w (pt i k w))⁻¹
    let j₁ := fun i k w => dg (jac i k w) (pt i k w)
    let j₂ := fun i k w => dg (dg (jac i k w)) (pt i k w)
    let P := fun i k w => dh (f i k w) (pt i k w)
    let P₁ := fun i k w => dh (jac i k w) (pt i k w)
    let P₂ := fun i k w => dh (dg (jac i k w)) (pt i k w)
    let Q := fun i k w => dh (dh (f i k w)) (pt i k w)
    let R := fun i k w => dh (dh (jac i k w)) (pt i k w)
    (∀ i, UniformFiniteMomentEnvelope μ 1 (i₀ i) ∧ UniformFiniteMomentEnvelope μ 1 (j₁ i) ∧
      UniformFiniteMomentEnvelope μ 1 (j₂ i) ∧ UniformFiniteMomentEnvelope μ d (P i) ∧
      UniformFiniteMomentEnvelope μ d (P₁ i) ∧ UniformFiniteMomentEnvelope μ d (P₂ i) ∧
      UniformFiniteMomentEnvelope μ (d*d) (Q i) ∧ UniformFiniteMomentEnvelope μ (d*d) (R i)) →
    let t₀ : T := ⟨0,le_rfl,by norm_num⟩
    let weights := fun k w => ∑ i,gaussianIntegrationByPartsWeight (Z w i) (P i (k,t₀) w*i₀ i (k,t₀) w)
      (P₁ i (k,t₀) w*i₀ i (k,t₀) w-P i (k,t₀) w*j₁ i (k,t₀) w*(i₀ i (k,t₀) w)^2)
    ∃ L ≥ 0, ∃ M ≥ 0, ∀ k,
      Integrable (weights k) μ ∧ (∫ w,|weights k w| ∂μ) ≤ L*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*weights k w ∂μ)| ≤ B*M*(κ k)^2/2 := by
  exact abs_smooth_gaussian_fixing_price_taylor_of_terminal_jet_envelopes_with_background_family
    μ n (fun _ => ξ) Z (fun _ => hξ) hZ (fun _ => hInd) hLaw F J hF hJ hm hC d hd κ hC₀
    hSize hPay hB₀ hB

/-- Each conditional cell can use its own nonnegative size. The sum of
its L⁴ budgets controls the grid remainder. -/
theorem abs_smooth_gaussian_fixing_price_taylor_of_cell_terminal_jet_envelopes_with_background_family
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : K → Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) (hZ : Measurable Z) (hInd : ∀ k, IndepFun (ξ k) Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    (d : Fin n → K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ)
    (hd₀ : ∀ i k, ∀ᵐ w ∂μ, 0 ≤ d i k w)
    (hd : ∀ i k, MemLp (d i k) 4 μ) (κ : K → ℝ) (C : Fin n → ℝ) (hC₀ : ∀ i, 0 ≤ C i)
    (hSize : ∀ i (k : K × ↥(Icc (0 : ℝ) 1)), lpNorm (d i k) 4 μ ≤ C i*κ k.1)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let T := ↥(Icc (0 : ℝ) 1)
    let Y := fun k t w => (ξ k w,gaussianTerminalFixings (F k t (ξ k w)) n (Z w))
    let f := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      F k.1 z.1 (ξ k.1 w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let jac := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      J k.1 z.1 (ξ k.1 w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let dh := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((1 : ℝ),0)
    let dg := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((0 : ℝ),1)
    let pt := fun (i : Fin n) (k : K × T) w => (k.2.val,Z w i)
    let i₀ := fun i k w => (jac i k w (pt i k w))⁻¹
    let j₁ := fun i k w => dg (jac i k w) (pt i k w)
    let j₂ := fun i k w => dg (dg (jac i k w)) (pt i k w)
    let P := fun i k w => dh (f i k w) (pt i k w)
    let P₁ := fun i k w => dh (jac i k w) (pt i k w)
    let P₂ := fun i k w => dh (dg (jac i k w)) (pt i k w)
    let Q := fun i k w => dh (dh (f i k w)) (pt i k w)
    let R := fun i k w => dh (dh (jac i k w)) (pt i k w)
    (∀ i, UniformFiniteMomentEnvelope μ 1 (i₀ i) ∧ UniformFiniteMomentEnvelope μ 1 (j₁ i) ∧
      UniformFiniteMomentEnvelope μ 1 (j₂ i) ∧ UniformFiniteMomentEnvelope μ (d i) (P i) ∧
      UniformFiniteMomentEnvelope μ (d i) (P₁ i) ∧ UniformFiniteMomentEnvelope μ (d i) (P₂ i) ∧
      UniformFiniteMomentEnvelope μ (d i*d i) (Q i) ∧ UniformFiniteMomentEnvelope μ (d i*d i) (R i)) →
    let t₀ : T := ⟨0,le_rfl,by norm_num⟩
    let weights := fun k w => ∑ i,gaussianIntegrationByPartsWeight (Z w i) (P i (k,t₀) w*i₀ i (k,t₀) w)
      (P₁ i (k,t₀) w*i₀ i (k,t₀) w-P i (k,t₀) w*j₁ i (k,t₀) w*(i₀ i (k,t₀) w)^2)
    ∃ L ≥ 0, ∃ M ≥ 0, ∀ k,
      Integrable (weights k) μ ∧ (∫ w,|weights k w| ∂μ) ≤ L*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*weights k w ∂μ)| ≤ B*M*(κ k)^2/2 := by
  intro T Y f jac dh dg pt i₀ j₁ j₂ P P₁ P₂ Q R hEnv t₀ weights
  obtain ⟨hCell,hSum⟩ := finite_cell_envelope_sum d hd₀ hd C (fun k => κ k.1) hSize
  let total := ∑ i,d i
  have hSq (i : Fin n) (k : K × T) : ∀ᵐ w ∂μ, |(d i*d i) k w| ≤ |(total*total) k w| := by
    filter_upwards [hCell i k] with w hw
    change |d i k w*d i k w| ≤ |total k w*total k w|
    rw [abs_mul,abs_mul]
    exact mul_le_mul hw hw (abs_nonneg _) (abs_nonneg _)
  exact abs_smooth_gaussian_fixing_price_taylor_of_terminal_jet_envelopes_with_background_family
    μ n ξ Z hξ hZ hInd hLaw F J hF hJ hm hC total (fun k => (hSum k).1) κ
    (Finset.sum_nonneg (fun i _ => hC₀ i)) (fun k => (hSum k).2) hPay hB₀ hB (fun i => by
      obtain ⟨hi,hj₁,hj₂,hP,hP₁,hP₂,hQ,hR⟩ := hEnv i
      exact ⟨hi,hj₁,hj₂,hP.mono_size (hCell i),hP₁.mono_size (hCell i),
        hP₂.mono_size (hCell i),hQ.mono_size (hSq i),hR.mono_size (hSq i)⟩)

/-- Each conditional cell can use its own nonnegative size. The sum of
its L⁴ budgets controls the grid remainder. -/
theorem abs_smooth_gaussian_fixing_price_taylor_of_cell_terminal_jet_envelopes
    {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (Z : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hZ : Measurable Z) (hInd : IndepFun ξ Z μ)
    (hLaw : μ.map Z = Measure.pi (fun _ => gaussianReal 0 1))
    (F : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
    (J : K → ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hF : ∀ k t e j x z, HasDerivAt (F k t e j x) (J k t e j x z) z)
    (hJ : ∀ k t e j x z, 0 < J k t e j x z)
    (hm : ∀ k j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ =>
      F k z.1.1 z.1.2.1 j z.1.2.2 z.2))
    (hC : ∀ k e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F k z.1 e j x z.2))
    (d : Fin n → K × ↥(Icc (0 : ℝ) 1) → Ω → ℝ)
    (hd₀ : ∀ i k, ∀ᵐ w ∂μ, 0 ≤ d i k w)
    (hd : ∀ i k, MemLp (d i k) 4 μ) (κ : K → ℝ) (C : Fin n → ℝ) (hC₀ : ∀ i, 0 ≤ C i)
    (hSize : ∀ i (k : K × ↥(Icc (0 : ℝ) 1)), lpNorm (d i k) 4 μ ≤ C i*κ k.1)
    {payoff : E × (Fin n → ℝ) → ℝ} (hPay : Measurable payoff) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let T := ↥(Icc (0 : ℝ) 1)
    let Y := fun k t w => (ξ w,gaussianTerminalFixings (F k t (ξ w)) n (Z w))
    let f := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      F k.1 z.1 (ξ w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let jac := fun (i : Fin n) (k : K × T) w (z : ℝ × ℝ) =>
      J k.1 z.1 (ξ w) i.val (fun j => (Y k.1 k.2.val w).2 ⟨j.val,j.isLt.trans i.isLt⟩) z.2
    let dh := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((1 : ℝ),0)
    let dg := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((0 : ℝ),1)
    let pt := fun (i : Fin n) (k : K × T) w => (k.2.val,Z w i)
    let i₀ := fun i k w => (jac i k w (pt i k w))⁻¹
    let j₁ := fun i k w => dg (jac i k w) (pt i k w)
    let j₂ := fun i k w => dg (dg (jac i k w)) (pt i k w)
    let P := fun i k w => dh (f i k w) (pt i k w)
    let P₁ := fun i k w => dh (jac i k w) (pt i k w)
    let P₂ := fun i k w => dh (dg (jac i k w)) (pt i k w)
    let Q := fun i k w => dh (dh (f i k w)) (pt i k w)
    let R := fun i k w => dh (dh (jac i k w)) (pt i k w)
    (∀ i, UniformFiniteMomentEnvelope μ 1 (i₀ i) ∧ UniformFiniteMomentEnvelope μ 1 (j₁ i) ∧
      UniformFiniteMomentEnvelope μ 1 (j₂ i) ∧ UniformFiniteMomentEnvelope μ (d i) (P i) ∧
      UniformFiniteMomentEnvelope μ (d i) (P₁ i) ∧ UniformFiniteMomentEnvelope μ (d i) (P₂ i) ∧
      UniformFiniteMomentEnvelope μ (d i*d i) (Q i) ∧ UniformFiniteMomentEnvelope μ (d i*d i) (R i)) →
    let t₀ : T := ⟨0,le_rfl,by norm_num⟩
    let weights := fun k w => ∑ i,gaussianIntegrationByPartsWeight (Z w i) (P i (k,t₀) w*i₀ i (k,t₀) w)
      (P₁ i (k,t₀) w*i₀ i (k,t₀) w-P i (k,t₀) w*j₁ i (k,t₀) w*(i₀ i (k,t₀) w)^2)
    ∃ L ≥ 0, ∃ M ≥ 0, ∀ k,
      Integrable (weights k) μ ∧ (∫ w,|weights k w| ∂μ) ≤ L*κ k ∧
      |(∫ w,payoff (Y k 1 w) ∂μ)-(∫ w,payoff (Y k 0 w) ∂μ)-
        (∫ w,payoff (Y k 0 w)*weights k w ∂μ)| ≤ B*M*(κ k)^2/2 := by
  exact abs_smooth_gaussian_fixing_price_taylor_of_cell_terminal_jet_envelopes_with_background_family
    μ n (fun _ => ξ) Z (fun _ => hξ) hZ (fun _ => hInd) hLaw F J hF hJ hm hC d hd₀ hd κ C hC₀
    hSize hPay hB₀ hB

/-- The derivatives used in the Gaussian terminal scores are jointly
measurable even when the entering states have only a measurable structure. -/
theorem measurable_gaussian_terminal_score_jets
    {E : Type*} [MeasurableSpace E] (F J : E → ℝ → ℝ → ℝ)
    (hm : Measurable (fun p : E × (ℝ × ℝ) => F p.1 p.2.1 p.2.2))
    (hC : ∀ e, ContDiff ℝ 3 (fun p : ℝ × ℝ => F e p.1 p.2))
    (hJ : ∀ e t z, HasDerivAt (F e t) (J e t z) z) :
    let f := fun e (p : ℝ × ℝ) => F e p.1 p.2
    let jac := fun e (p : ℝ × ℝ) => J e p.1 p.2
    let dh := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((1 : ℝ),0)
    let dg := fun (H : ℝ × ℝ → ℝ) p => fderiv ℝ H p ((0 : ℝ),1)
    Measurable (Function.uncurry jac) ∧
      Measurable (Function.uncurry (fun e => dg (jac e))) ∧
      Measurable (Function.uncurry (fun e => dg (dg (jac e)))) ∧
      Measurable (Function.uncurry (fun e => dh (f e))) ∧
      Measurable (Function.uncurry (fun e => dh (jac e))) ∧
      Measurable (Function.uncurry (fun e => dh (dg (jac e)))) ∧
      Measurable (Function.uncurry (fun e => dh (dh (f e)))) ∧
      Measurable (Function.uncurry (fun e => dh (dh (jac e)))) := by
  intro f jac dh dg
  have hJac : jac = fun e => dg (f e) := by
    funext e p
    have hLine : HasDerivAt (fun z : ℝ => (p.1,z)) ((0 : ℝ),1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hD := (((hC e).differentiable (by norm_num)) p).hasFDerivAt.comp_hasDerivAt p.2 hLine
    exact (hJ e p.1 p.2).unique hD
  have hNext {H : ℝ × ℝ → ℝ} {n : ℕ∞ω} (h : ContDiff ℝ (n+1) H) (v : ℝ × ℝ) :
      ContDiff ℝ n (fun p => fderiv ℝ H p v) :=
    (h.contDiff_fderiv_apply le_rfl).comp (contDiff_id.prodMk contDiff_const)
  have hStep (H : E → ℝ × ℝ → ℝ) (hM : Measurable (Function.uncurry H))
      (hD : ∀ e, Differentiable ℝ (H e)) (v : ℝ × ℝ) :
      Measurable (Function.uncurry (fun e p => fderiv ℝ (H e) p v)) :=
    DufetelleMath.MeasureTheory.measurable_parameter_fderiv_apply H hM hD v
  have hJac₂ (e : E) : ContDiff ℝ 2 (jac e) := by
    rw [hJac]
    exact hNext (hC e) (0,1)
  have hJacG₁ (e : E) : ContDiff ℝ 1 (dg (jac e)) := hNext (hJac₂ e) (0,1)
  have hJacH₁ (e : E) : ContDiff ℝ 1 (dh (jac e)) := hNext (hJac₂ e) (1,0)
  have hF₀ e : Differentiable ℝ (f e) := (hC e).differentiable (by norm_num)
  have hJac₀ e : Differentiable ℝ (jac e) := (hJac₂ e).differentiable (by norm_num)
  have hP : Measurable (Function.uncurry (fun e => dh (f e))) := hStep f hm hF₀ (1,0)
  have hJm : Measurable (Function.uncurry jac) := hJac.symm ▸ hStep f hm hF₀ (0,1)
  have hJg := hStep jac hJm hJac₀ (0,1)
  have hJh := hStep jac hJm hJac₀ (1,0)
  have hG' : ∀ e, Differentiable ℝ (dg (jac e)) := fun e => (hJacG₁ e).differentiable (by norm_num)
  refine ⟨hJm,hJg,hStep _ hJg hG' (0,1),hP,hJh,hStep _ hJg hG' (1,0),?_,?_⟩
  · exact hStep _ hP (fun e => (hNext (hC e) (1,0) : ContDiff ℝ 2 (dh (f e))).differentiable (by norm_num)) (1,0)
  · exact hStep _ hJh (fun e => (hJacH₁ e).differentiable (by norm_num)) (1,0)

end DufetelleMath.MathematicalFinance
