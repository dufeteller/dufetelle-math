/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalGeneratorTest
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Compact smooth approximations of linear coordinates for the physical CIR generator. -/

open Filter
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem cirCoordinate_testBounds {g : ℝ × ℝ → ℝ} (hg : IsCIRGeneratorTest g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z,
      |cirPricePartial g z| ≤ M ∧ |cirFactorPartial g z| ≤ M ∧
      |cirPricePartial (cirPricePartial g) z| ≤ M ∧
      |cirFactorPartial (cirPricePartial g) z| ≤ M ∧
      |cirFactorPartial (cirFactorPartial g) z| ≤ M := by
  have bound {u : ℝ × ℝ → ℝ} (hu : IsCIRGeneratorTest u) : ∃ B, ∀ z, |u z| ≤ B := by
    simpa only [Real.norm_eq_abs] using hu.2.exists_bound_of_continuous hu.1.continuous
  obtain ⟨A, hA⟩ := bound hg.price
  obtain ⟨B, hB⟩ := bound hg.factor
  obtain ⟨C, hC⟩ := bound hg.price.price
  obtain ⟨D, hD⟩ := bound hg.price.factor
  obtain ⟨F, hF⟩ := bound hg.factor.factor
  let M := max A (max B (max C (max D F)))
  have h : A ≤ M ∧ B ≤ M ∧ C ≤ M ∧ D ≤ M ∧ F ≤ M := by
    simp only [← max_le_iff]
    exact le_rfl
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨M, (abs_nonneg _).trans ((hA 0).trans a), fun z =>
    ⟨(hA z).trans a, (hB z).trans b, (hC z).trans c, (hD z).trans d, (hF z).trans e⟩⟩

private theorem cirCoordinate_scaleBounds {g : ℝ × ℝ → ℝ} {a M : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (z : ℝ × ℝ)
    (h : |cirPricePartial g (a • z)| ≤ M ∧ |cirFactorPartial g (a • z)| ≤ M ∧
      |cirPricePartial (cirPricePartial g) (a • z)| ≤ M ∧
      |cirFactorPartial (cirPricePartial g) (a • z)| ≤ M ∧
      |cirFactorPartial (cirFactorPartial g) (a • z)| ≤ M) :
    let f := a⁻¹ • (fun w : ℝ × ℝ => g (a • w))
    |cirPricePartial f z| ≤ M ∧ |cirFactorPartial f z| ≤ M ∧
    |cirPricePartial (cirPricePartial f) z| ≤ M ∧
    |cirFactorPartial (cirPricePartial f) z| ≤ M ∧
    |cirFactorPartial (cirFactorPartial f) z| ≤ M := by
  intro f
  have hd (w : ℝ × ℝ) : fderiv ℝ f w = fderiv ℝ g (a • w) := by
    rw [show f = a⁻¹ • (fun w => g (a • w)) from rfl, fderiv_const_smul_field,
      Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ ha.ne']
  have hp : cirPricePartial f = fun w => cirPricePartial g (a • w) := by
    funext w
    rw [cirPricePartial, hd, cirPricePartial]
  have hf : cirFactorPartial f = fun w => cirFactorPartial g (a • w) := by
    funext w
    rw [cirFactorPartial, hd, cirFactorPartial]
  have hs (u : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (hu : |fderiv ℝ u (a • z) v| ≤ M) :
      |fderiv ℝ (fun w => u (a • w)) z v| ≤ M := by
    rw [fderiv_comp_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans hu
  rw [hp, hf]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₁, h₂, hs (cirPricePartial g) (1,0) h₃, hs (cirPricePartial g) (0,1) h₄,
    hs (cirFactorPartial g) (0,1) h₅⟩

/-- Each real linear coordinate admits smooth compact approximants whose first
and second partial derivatives in the physical generator are uniformly bounded. -/
theorem exists_cirCoordinateCutoffs (p : (ℝ × ℝ) →L[ℝ] ℝ) :
    ∃ (M : ℝ) (f : ℕ → ℝ × ℝ → ℝ), 0 ≤ M ∧ (∀ n, IsCIRGeneratorTest (f n)) ∧
      (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (p z))) ∧
      (∀ n z, |cirPricePartial (f n) z| ≤ M ∧ |cirFactorPartial (f n) z| ≤ M ∧
        |cirPricePartial (cirPricePartial (f n)) z| ≤ M ∧
        |cirFactorPartial (cirPricePartial (f n)) z| ≤ M ∧
        |cirFactorPartial (cirFactorPartial (f n)) z| ≤ M) := by
  obtain ⟨b, _, hbc, hb, _, hb₀⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : ℝ × ℝ)) univ_mem
  let g (z : ℝ × ℝ) := p z * b z
  have hg : IsCIRGeneratorTest g := ⟨p.contDiff.mul hb, hbc.mul_left⟩
  obtain ⟨M, hM, hbound⟩ := cirCoordinate_testBounds hg
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ha₁ (n : ℕ) : a n ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by simp)).trans (by norm_num)
  let f (n : ℕ) := (a n)⁻¹ • (fun z : ℝ × ℝ => g (a n • z))
  refine ⟨M, f, hM, ?_, ?_, fun n z =>
    cirCoordinate_scaleBounds (ha n) (ha₁ n) z (hbound (a n • z))⟩
  · intro n
    change IsCIRGeneratorTest (fun z => (a n)⁻¹ * g (a n • z))
    exact ⟨contDiff_const.mul (hg.1.comp (contDiff_const_smul (a n))),
      (hg.2.comp_smul (ha n).ne').mul_left⟩
  · intro z
    have ht : Tendsto (fun n => a n • z) atTop (𝓝 0) := by
      simpa only [zero_smul] using
        (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).smul_const z
    have hv (n : ℕ) : f n z = p z * b (a n • z) := by
      change (a n)⁻¹ * (p (a n • z) * b (a n • z)) = _
      rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel_left₀ (ha n).ne']
    simp_rw [hv]
    simpa only [Function.comp_apply, hb₀, mul_one] using
      ((hb.continuous.tendsto 0).comp ht).const_mul (p z)

end DufetelleMath.MathematicalFinance
