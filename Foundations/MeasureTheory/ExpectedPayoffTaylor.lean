/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.WeightedQuadraticResidual
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Expected payoff Taylor bounds from weighted path remainders. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A pathwise first-order expansion of a vector of fixings gives the
corresponding expected payoff expansion for a bounded smooth payoff. -/
theorem abs_expected_payoff_linearization_error_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Z P : Ω → E} {A D : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hZ : AEStronglyMeasurable Z μ) (hP : AEStronglyMeasurable P μ)
    (hA : MemLp A 2 μ) (hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω)
    (hD : AEStronglyMeasurable D μ) (hD₄ : Integrable (fun ω => (D ω)^4) μ)
    {f : E → ℝ} {Df : E → E →L[ℝ] ℝ} (hf : Continuous f) (hDf : Continuous Df)
    {B K L ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hBound : ∀ x, |f x| ≤ B)
    (hDerivBound : ∀ x, ‖Df x‖ ≤ L)
    (hTaylor : ∀ x z, |f z-f x-Df x (z-x)| ≤ K*‖z-x‖^2)
    (hPair : ∀ᵐ ω ∂μ, ‖Z ω-X ω‖ ≤ D ω)
    (hPath : ∀ᵐ ω ∂μ, ‖Z ω-X ω-P ω‖ ≤ A ω*(ε^2+(D ω)^2)) :
    let H := fun ω => Df (X ω) (P ω)
    let W := fun ω => K+L*A ω
    Integrable H μ ∧ |(∫ ω,f (Z ω) ∂μ)-(∫ ω,f (X ω) ∂μ)-(∫ ω,H ω ∂μ)| ≤
      Real.sqrt (∫ ω,(W ω)^2 ∂μ)*(ε^2+Real.sqrt (∫ ω,(D ω)^4 ∂μ)) := by
  intro H W
  let fX := fun ω => f (X ω)
  let fZ := fun ω => f (Z ω)
  let R := fun ω => fZ ω-fX ω-H ω
  have hW : MemLp W 2 μ := (memLp_const K).add (hA.const_mul L)
  have hW₀ : ∀ᵐ ω ∂μ, 0 ≤ W ω := hA₀.mono (fun ω h => add_nonneg hK (mul_nonneg hL h))
  have hfX : AEStronglyMeasurable fX μ := hf.comp_aestronglyMeasurable hX
  have hfZ : AEStronglyMeasurable fZ μ := hf.comp_aestronglyMeasurable hZ
  have hHm : AEStronglyMeasurable H μ :=
    (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hP (hDf.comp_aestronglyMeasurable hX)
  have hRm : AEStronglyMeasurable R μ := (hfZ.sub hfX).sub hHm
  have hR : ∀ᵐ ω ∂μ, |R ω| ≤ W ω*(ε^2+(D ω)^2) := by
    filter_upwards [hA₀,hPair,hPath] with ω hAω hPairω hPathω
    let a := f (Z ω)-f (X ω)-Df (X ω) (Z ω-X ω)
    let b := Df (X ω) (Z ω-X ω-P ω)
    have hEq : R ω = a+b := by simp only [R,fZ,fX,H,a,b,map_sub]; ring
    have hA' : |a| ≤ K*(ε^2+(D ω)^2) := (hTaylor _ _).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hPairω 2).trans (by linarith only [sq_nonneg ε])) hK)
    have hB' : |b| ≤ L*(A ω*(ε^2+(D ω)^2)) := by
      dsimp only [b]
      rw [← Real.norm_eq_abs]
      exact ((Df (X ω)).le_opNorm _).trans
        (mul_le_mul (hDerivBound _) hPathω (norm_nonneg _) hL)
    rw [hEq]
    exact ((abs_add_le _ _).trans (add_le_add hA' hB')).trans_eq (by dsimp only [W]; ring)
  obtain ⟨hRi,hBoundR⟩ := integrable_expected_weighted_quadratic_residual_le hRm hW hW₀ hD hD₄ ε hR
  have hInt (Y : Ω → E) (hY : AEStronglyMeasurable Y μ) : Integrable (fun ω => f (Y ω)) μ :=
    (integrable_const B).mono' (hf.comp_aestronglyMeasurable hY) (ae_of_all _ (fun ω => hBound (Y ω)))
  have hXi : Integrable fX μ := hInt X hX
  have hZi : Integrable fZ μ := hInt Z hZ
  have hHi : Integrable H μ := ((hZi.sub hXi).sub hRi).congr (ae_of_all _ (fun ω => by
    change fZ ω-fX ω-(fZ ω-fX ω-H ω) = H ω
    ring))
  have he : (∫ ω,R ω ∂μ) = (∫ ω,fZ ω ∂μ)-(∫ ω,fX ω ∂μ)-(∫ ω,H ω ∂μ) := by
    calc
      _ = (∫ ω,(fZ-fX) ω ∂μ)-(∫ ω,H ω ∂μ) := integral_sub (hZi.sub hXi) hHi
      _ = _ := congrArg (fun a => a-(∫ ω,H ω ∂μ)) (integral_sub hZi hXi)
  exact ⟨hHi,he ▸ hBoundR⟩

end DufetelleMath.MeasureTheory
