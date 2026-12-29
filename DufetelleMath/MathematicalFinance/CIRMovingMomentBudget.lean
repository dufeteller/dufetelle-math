/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedMomentLinear
import DufetelleMath.MathematicalFinance.CIRRelativeScalarMomentProfiles

/-! Enlarge a trace bound without changing its operator. The square integrals of the profiles yield the same constants as for the fixed weight. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)

theorem HasBoundedLinearMomentTraces.mono {X Y ι Θ' κ : Type} {W : ι → Type}
    {σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup}
    {δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup}
    {p : ∀ j, Θ' → κ → Y → W j} {a : ∀ j, Θ' → κ → X → W j} {K L : ℝ}
    (h : HasBoundedLinearMomentTraces σ δ p a K) (hle : K ≤ L) :
    HasBoundedLinearMomentTraces σ δ p a L := by
  obtain ⟨S,hS,eS⟩ := h
  exact ⟨S,hS.trans hle,eS⟩

theorem cirMovingProfile_norm (hf : MemLp ψ 2 γ) :
    ‖hf.toLp ψ‖ = Real.sqrt (∫ y, (ψ y)^2 ∂γ) := by
  have he : ‖hf.toLp ψ‖^2 = ∫ y, (ψ y)^2 ∂γ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [Real.inner_apply,hy,sq]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt he)

theorem cirMovingMomentBound_le (s : ℕ) {A C D E : ℝ} (hc : C ≤ A) (he : E ≤ D) :
    max A ((s+2 : ℝ)*max C E) ≤ cirPairedMomentBudget s A D :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (max_le_max hc he) (by positivity))

end DufetelleMath.MathematicalFinance
