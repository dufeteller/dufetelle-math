/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianTransportDirectionalScores
import DufetelleMath.MathematicalFinance.VarianceClockItoFourthNoise

/-! An L² budget for the first relative height score of a variance-clock cell. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- The L² directional size of the first height jet adds the calendar
norm to the maximal norm of the additive shock. -/
theorem varianceClock_first_height_envelope_memLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → ℝ} {κ M : ℝ} (hκ : 0 ≤ κ) (hN : MemLp N 2 μ)
    (hSize : lpNorm N 2 μ ≤ M*κ) :
    let d := fun ω => N ω+κ
    MemLp d 2 μ ∧ lpNorm d 2 μ ≤ (M+1)*κ := by
  intro d
  have hConst := memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) κ
  have hD : MemLp d 2 μ := hN.add hConst
  refine ⟨hD,?_⟩
  have hTri := lpNorm_add_le (μ := μ) (g := fun _ : Ω => κ) hN (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  change lpNorm d 2 μ ≤ lpNorm N 2 μ+lpNorm (fun _ : Ω => κ) 2 μ at hTri
  have hMass : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [lpNorm_const (by norm_num) (by infer_instance : NeZero μ).out,hMass,Real.one_rpow,mul_one,Real.norm_of_nonneg hκ] at hTri
  exact (hTri.trans (add_le_add hSize le_rfl)).trans_eq (by ring)

/-- Occupation and spatial-jet moment bounds give a common L¹ bound for
the relative height score, linear in the calendar size of the shock.
The additive shock may be correlated with all coefficient budgets. -/
theorem varianceClock_first_score_L1_of_height_jet_budgets
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U B L K M : ℝ} (hM : 0 ≤ M)
    (g inv jacG C S Q₂ V₂ V₁ : Ω → ℝ) (P Y N : E → Ω → ℝ) (κ : E → ℝ)
    (hg : HasLaw g (gaussianReal 0 1) μ) (hi : HasAllFiniteMoments μ inv)
    (hJacG : HasAllFiniteMoments μ jacG)
    (hC : HasAllFiniteMoments μ C) (hS : HasAllFiniteMoments μ S)
    (hQ₂ : HasAllFiniteMoments μ Q₂) (hV₂ : HasAllFiniteMoments μ V₂)
    (hV₁ : HasAllFiniteMoments μ V₁)
    (hκ : ∀ k, 0 ≤ κ k) (hN : ∀ k, MemLp (N k) 2 μ)
    (hSize : ∀ k, lpNorm (N k) 2 μ ≤ M*κ k)
    (hP : ∀ k, AEStronglyMeasurable (P k) μ) (hY : ∀ k, AEStronglyMeasurable (Y k) μ) :
    let d := fun k ω => N k ω+κ k
    let b := fun ω => 2+4*U*B*V₂ ω
    let b₁ := fun ω => C ω*Q₂ ω+2*U*L*S ω*V₂ ω+U^2*K*b ω*S ω*V₁ ω
    (∀ k, ∀ᵐ ω ∂μ, |P k ω| ≤ b ω*d k ω ∧ |Y k ω| ≤ b₁ ω*d k ω) →
    let score := fun k ω => gaussianIntegrationByPartsWeight (g ω) (inv ω*P k ω)
      (inv ω*Y k ω-P k ω*jacG ω*(inv ω)^2)
    ∃ A ≥ 0, ∀ k, Integrable (score k) μ ∧ (∫ ω,|score k ω| ∂μ) ≤ A*κ k := by
  intro d b b₁ hBnd score
  have hb : HasAllFiniteMoments μ b := (HasAllFiniteMoments.const 2).add
    ((HasAllFiniteMoments.const (4*U*B)).mul hV₂)
  have hb₁ : HasAllFiniteMoments μ b₁ := ((hC.mul hQ₂).add
    (((HasAllFiniteMoments.const (2*U*L)).mul hS).mul hV₂)).add
      ((((HasAllFiniteMoments.const (U^2*K)).mul hb).mul hS).mul hV₁)
  have hd (k : E) : MemLp (d k) 2 μ ∧ lpNorm (d k) 2 μ ≤ (M+1)*κ k :=
    varianceClock_first_height_envelope_memLp (hκ k) (hN k) (hSize k)
  have hAbs (k : E) : ∀ᵐ ω ∂μ, |P k ω| ≤ |b ω| *|d k ω| ∧ |Y k ω| ≤ |b₁ ω| *|d k ω| := by
    filter_upwards [hBnd k] with ω h
    exact ⟨h.1.trans (by rw [← abs_mul]; exact le_abs_self _),
      h.2.trans (by rw [← abs_mul]; exact le_abs_self _)⟩
  exact gaussian_first_score_uniform_L1_gain μ g inv jacG b b₁ P Y d hg hi hJacG hb hb₁
    (fun k => (hd k).1) hP hY hAbs κ (by positivity) (fun k => (hd k).2)

/-- One direction can be used in the first and second Gaussian score
budgets by adding its additive shock norm, calendar norm, and square
root of the weighted quadratic occupation. -/
theorem varianceClock_second_height_envelope_memLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N A : Ω → ℝ} {v κ M : ℝ} (hv : 0 ≤ v) (hκ : 0 ≤ κ)
    (hN : MemLp N 4 μ) (hSize : lpNorm N 4 μ ≤ M*κ)
    (hA₀ : ∀ᵐ ω ∂μ, 0 ≤ A ω) (hA : MemLp A 2 μ)
    (hB : (∫ ω,(A ω)^2 ∂μ) ≤ v^2*κ^4) :
    let d := fun ω => N ω+κ+Real.sqrt (A ω)
    MemLp d 4 μ ∧ lpNorm d 4 μ ≤ (M+1+Real.sqrt v)*κ := by
  intro d
  let Q := fun ω => Real.sqrt (A ω)
  obtain ⟨hQ,hQL⟩ := varianceClock_sqrt_quadraticOccupation_L4 hv hκ hA₀ hA hB
  have hConst := memLp_const (μ := μ) (p := (4 : ℝ≥0∞)) κ
  have hN₁ : MemLp (fun ω => N ω+κ) 4 μ := hN.add hConst
  have hD : MemLp d 4 μ := hN₁.add hQ
  refine ⟨hD,?_⟩
  have hTri : lpNorm d 4 μ ≤ lpNorm (fun ω => N ω+κ) 4 μ+lpNorm Q 4 μ :=
    lpNorm_add_le hN₁ (by norm_num)
  have hN₂ : lpNorm (fun ω => N ω+κ) 4 μ ≤ lpNorm N 4 μ+lpNorm (fun _ : Ω => κ) 4 μ :=
    lpNorm_add_le hN (by norm_num)
  have hMass : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [lpNorm_const (by norm_num) (by infer_instance : NeZero μ).out,hMass,
    Real.one_rpow,mul_one,Real.norm_of_nonneg hκ] at hN₂
  exact (hTri.trans (add_le_add (hN₂.trans (add_le_add hSize le_rfl)) hQL)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
