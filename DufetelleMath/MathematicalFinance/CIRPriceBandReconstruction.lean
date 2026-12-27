/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerSquareSections
import DufetelleMath.MathematicalFinance.CIRTimePriceBochnerLocalization

/-! Reconstruction in smooth weighted price norms from compatible unit bands. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "C" => (ENNReal.ofReal (Real.exp 1)*∑' k : ℤ, ENNReal.ofReal (Real.exp (-|(k : ℝ)|)))

/-- The common square-norm loss for passage from unit bands to smooth weights. -/
noncomputable def cirPriceBandReconstructionBound : ℝ :=
  (C ^ ((1 : ℝ)/2)).toReal

theorem cirPriceBandReconstructionBound_nonneg : 0 ≤ cirPriceBandReconstructionBound :=
  ENNReal.toReal_nonneg

private theorem cirPriceBandBudget_rpow (b : ℝ) :
    (C * ENNReal.ofReal b ^ (2 : ℝ)) ^ ((1 : ℝ)/2) =
      C ^ ((1 : ℝ)/2) * ENNReal.ofReal b := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.rpow_mul]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] {τ : Measure ℝ} [SFinite τ]
local notation "I[" j "]" => Icc (j : ℝ) ((j : ℝ)+1)
local notation "ν[" j "]" => volume.comap (Subtype.val : I[j] → ℝ)
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))

/-- A common physical field represented on all unit bands has a square-time
representative for every smooth center. The same constant works for every time measure. -/
theorem exists_cirPriceBandTimeSections
    (f : ℝ × ℝ → E) (hf : StronglyMeasurable f) {B : ℝ} (hB : 0 ≤ B)
    (v : ∀ k : ℤ, Lp (Lp E 2 (ν[k])) 2 τ)
    (hvB : ∀ k : ℤ, ‖v k‖ ≤ B)
    (hv : ∀ k : ℤ, ∀ᵐ t ∂τ, (fun x : I[k] => f (t,x)) =ᵐ[ν[k]] v k t)
    (j : ℤ) [SecondCountableTopology (Lp E 2 (μ[j]))] :
    ∃ U : Lp (Lp E 2 (μ[j])) 2 τ, ‖U‖ ≤ cirPriceBandReconstructionBound * B ∧
      ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[volume] U t := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hL := memLp_cirPriceBandTime_of_bochner_unit_bands f hf v hvB hv j
  obtain ⟨U,hU,he⟩ := exists_bochnerSquareSections f hf hL
  have hw : Continuous (cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
  have hAC : volume ≪ μ[j] :=
    withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  refine ⟨U,?_,he.mono fun _ ht => hAC.ae_eq ht⟩
  have hn := eLpNorm_cirPriceBandTime_le_of_bochner_unit_bands f hf v hvB hv j
  dsimp only at hn
  rw [cirPriceBandBudget_rpow B,← hU] at hn
  have hfin : C ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top summable_cirPriceBandEnvelope.tsum_ofReal_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hfin) ENNReal.ofReal_ne_top) hn
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] at h
  exact h

end DufetelleMath.MathematicalFinance
