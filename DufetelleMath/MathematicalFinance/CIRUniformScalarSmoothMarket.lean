/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceMass
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePhysicalAgreement
import Foundations.Analysis.WeightedScalarSmoothPriceTimeJet

/-! Bounded smooth market surfaces in the stationary uniform scalar price space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "J[" j "]" => weightedScalarPriceTimeJet (hw j) (hp j) hT s

/-- Bounded smooth market jets have a single physical representative across
all localization weights, with a uniform finite-mass budget. -/
theorem exists_cirUniformScalarPriceTimeSpace_of_smooth (u : Fin (s+2) → C(Θ,A))
    {B : ℝ} (hB : 0 ≤ B) (hU : ∀ k, ‖u k‖ ≤ B)
    (hD : ∀ (t : Θ) (k : Fin (s+1)) x,
      HasDerivAt (fun y => u k.castSucc t y) (u k.succ t x) x) :
    let C := Real.sqrt cirUniformScalarPriceMass.toReal
    ∃ U : cirUniformScalarPriceTimeSpace hT s,
      ‖U‖ ≤ max (C*B) ((s+2 : ℝ)*(Real.sqrt T*(C*B))) ∧
      ∀ j t (k : Fin (s+1)), ((U.val j).val.1 t).val k =ᵐ[volume] u k.castSucc t := by
  intro C
  have hLocal (j : ℤ) :
      ∃ V : J[j], ‖V‖ ≤ max (C*B) ((s+2 : ℝ)*(Real.sqrt T*(C*B))) ∧
        ∀ t (k : Fin (s+1)), (V.val.1 t).val k =ᵐ[volume] u k.castSucc t := by
    let : IsFiniteMeasure (ω[j]) :=
      ⟨(cirScalarPriceWeight_univ_le j).trans_lt (lt_top_iff_ne_top.mpr cirUniformScalarPriceMass_ne_top)⟩
    let Cj := (measureUnivNNReal (ω[j]) : ℝ)^((2 : ℝ≥0∞).toReal⁻¹)
    have hCj : Cj ≤ C := by
      change ((ω[j]) univ).toReal ^ ((2 : ℝ≥0∞).toReal⁻¹) ≤ C
      rw [show (2 : ℝ≥0∞).toReal⁻¹ = (1/2 : ℝ) by norm_num,← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_mono cirUniformScalarPriceMass_ne_top (cirScalarPriceWeight_univ_le j))
    have hj := exists_weightedScalarPriceTimeJet_of_smooth (hw j) (hp j) hT s u hB hU hD
    have hCB := mul_le_mul_of_nonneg_right hCj hB
    have hSpace : ‖hj.choose‖ ≤ max (C*B) ((s+2 : ℝ)*(Real.sqrt T*(C*B))) :=
      hj.choose_spec.1.trans (max_le_max hCB
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCB (Real.sqrt_nonneg _)) (by positivity)))
    exact ⟨hj.choose,hSpace,hj.choose_spec.2.1⟩
  let V (j : ℤ) := (hLocal j).choose
  have hBound (j : ℤ) : ‖V j‖ ≤ max (C*B) ((s+2 : ℝ)*(Real.sqrt T*(C*B))) := (hLocal j).choose_spec.1
  have hRep (j : ℤ) (t : Θ) (k : Fin (s+1)) : ((V j).val.1 t).val k =ᵐ[volume] u k.castSucc t :=
    (hLocal j).choose_spec.2 t k
  have hU := exists_cirUniformScalarPriceTimeSpace_of_bound hT s V ((norm_nonneg (V 0)).trans (hBound 0)) hBound
    (fun j k t => (hRep j t 0).trans (hRep k t 0).symm)
  refine ⟨hU.choose,hU.choose_spec.1,fun j t k => ?_⟩
  have he : (((hU.choose.val j).val.1 t).val k) = ((V j).val.1 t).val k :=
    congrArg (fun U : J[j] => (U.val.1 t).val k) (hU.choose_spec.2 j)
  have hSame : ((hU.choose.val j).val.1 t).val k =ᵐ[volume] ((V j).val.1 t).val k :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : Lp ℝ 2 (ω[j]) => z x) he
  exact hSame.trans (hRep j t k)

end DufetelleMath.MathematicalFinance
