/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceMass
import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePhysicalAgreement
import Foundations.Analysis.WeightedScalarPriceTimeOnly

/-! Spatially constant continuous paths with one budget across all price weights. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "μ[" j "]" => (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "J[" j "]" => weightedScalarPriceTimeJet (hw j) (hp j) hT s

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace cirScalarPriceWeight_finite

/-- The order-zero value is the given time path at every center. The
mixed norm uses the square root of the common upper price mass. -/
theorem exists_cirUniformScalarPriceTimeSpace_of_time_by_weight (f : C(Θ,ℝ)) :
    let C := Real.sqrt cirUniformScalarPriceMass.toReal
    ∃ U : cirUniformScalarPriceTimeSpace hT s,
      ‖U‖ ≤ max 1 (Real.sqrt T)*(C*‖f‖) ∧
      ∀ j t, ((U.val j).val.1 t).val 0 =ᵐ[volume] fun _ => f t := by
  intro C
  let B := max 1 (Real.sqrt T)*(C*‖f‖)
  have hC (j : ℤ) : ‖Lp.const 2 (μ[j]) (1 : ℝ)‖ ≤ C := by
    refine (Lp.norm_const_le 2 (μ[j]) (1 : ℝ)).trans ?_
    rw [norm_one,one_mul,show 1 / (2 : ℝ≥0∞).toReal = (1/2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow,measureReal_def]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono cirUniformScalarPriceMass_ne_top (cirScalarPriceWeight_univ_le j))
  have hLocal (j : ℤ) : ∃ U : J[j], ‖U‖ ≤ B ∧ ∀ t, ((U.val.1 t).val 0 : Lp ℝ 2 (μ[j])) =ᵐ[volume] fun _ => f t := by
    have hj : ∃ U : J[j], ‖U‖ ≤ max 1 (Real.sqrt T)*(‖f‖*‖Lp.const 2 (μ[j]) (1 : ℝ)‖) ∧
        ∀ t : Θ, ((U.val.1 t).val 0 : Lp ℝ 2 (μ[j])) =ᵐ[volume] fun _ => f t :=
      @exists_weightedScalarPriceTimeJet_of_time (cirScalarPriceWeight j) (hw j) (hp j)
        (cirScalarPriceWeight_finite j) T hT s f
    let U := hj.choose
    have hu := hj.choose_spec.1
    have hRep := hj.choose_spec.2
    have hb : ‖f‖*‖Lp.const 2 (μ[j]) (1 : ℝ)‖ ≤ C*‖f‖ :=
      (mul_le_mul_of_nonneg_left (hC j) (norm_nonneg _)).trans_eq (mul_comm _ _)
    exact ⟨U,hu.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans (le_max_left _ _))),hRep⟩
  let U (j : ℤ) := (hLocal j).choose
  have hN (j : ℤ) : ‖U j‖ ≤ B := (hLocal j).choose_spec.1
  have hRep (j : ℤ) (t : Θ) : ((U j).val.1 t).val 0 =ᵐ[volume] (fun _ => f t) := (hLocal j).choose_spec.2 t
  have h := exists_cirUniformScalarPriceTimeSpace_of_bound hT s U ((norm_nonneg (U 0)).trans (hN 0))
    hN (fun j k t => (hRep j t).trans (hRep k t).symm)
  refine ⟨h.choose,h.choose_spec.1,fun j t => ?_⟩
  have he : (((h.choose.val j).val.1 t).val 0) = ((U j).val.1 t).val 0 :=
    congrArg (fun u : J[j] => (u.val.1 t).val 0) (h.choose_spec.2 j)
  have hPoint : ((h.choose.val j).val.1 t).val 0 =ᵐ[volume] ((U j).val.1 t).val 0 :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : Lp ℝ 2 (μ[j]) => z x) he
  exact hPoint.trans (hRep j t)

end DufetelleMath.MathematicalFinance
