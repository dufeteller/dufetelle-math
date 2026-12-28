/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootFibrePriceGraph
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms

/-! Uniform unit-band estimates of the square-root CIR fibre observation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirSqrtFibreBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirSqrtFibreBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirProductPivotSections hν hr j heavy
local notation "L" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "E" => cirSquareRootFibrePriceGraphMap hν hr j heavy
local notation "C" => 2*(if heavy then ν+1 else ν)/rate
local notation "D" => (4/rate^2 : ℝ)
local notation "K" => max (Real.sqrt (C+D)) (Real.sqrt (ν/rate))

private theorem sqrtFibre_component_norm_le (i : Fin 3) (u : V) :
    ‖cirClosedEnergyGraph_component ν rate μe i u‖ ≤ ‖u‖ := by
  let A := cirClosedEnergyGraph_component ν rate μe i
  exact (A.le_opNorm u).trans ((mul_le_mul_of_nonneg_right
    (norm_cirClosedEnergyGraph_component_op_le (ν := ν) (rate := rate) i) (norm_nonneg u)).trans_eq (one_mul _))

private theorem norm_cirSquareRootFibreHardy_le (u : V) : ‖L u‖ ≤ Real.sqrt (C+D)*‖u‖ := by
  have hν' : 0 < ν := lt_trans zero_lt_one hν
  have hShape : 0 ≤ (if heavy then ν+1 else ν) := by split <;> linarith
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) hShape) hr.le
  have hD : 0 ≤ D := by positivity
  let X := cirClosedEnergyGraph_component ν rate μe 0
  let Y := cirClosedEnergyGraph_component ν rate μe 2
  have h := (cirClosedEnergyGraph_hardy_multiplier hν hr j heavy false u).2
  have hsq : ‖L u‖^2 = ∫ z, (Real.sqrt z.2*X u z)^2 ∂μe := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z hz
    change ⟪L u z,L u z⟫_ℝ = _
    rw [show L u z = Real.sqrt z.2*X u z from hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [hsq,mul_pow,Real.sq_sqrt (add_nonneg hC hD),add_mul]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sqrtFibre_component_norm_le j heavy 0 u) 2) hC)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sqrtFibre_component_norm_le j heavy 2 u) 2) hD))

/-- The factor-valued price Sobolev observation has a common Hardy and gradient
budget that does not depend on the center of the price weight. -/
theorem norm_cirSquareRootFibrePriceGraphMap_le : ‖E‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((Real.sqrt_nonneg _).trans (le_max_left _ _)) fun u => ?_
  let X := cirClosedEnergyGraph_component ν rate μe 1
  let k := Real.sqrt (ν/rate)
  change max ‖S (L u)‖ ‖S (k • X u)‖ ≤ K*‖u‖
  rw [(S).norm_map,(S).norm_map,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact max_le
    ((norm_cirSquareRootFibreHardy_le hν hr j heavy u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)))
    ((mul_le_mul_of_nonneg_left (sqrtFibre_component_norm_le j heavy 1 u) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)))

/-- Each unit price band has a continuous square-root-factor trace with the same
bound at both stationary weights, and with its actual Bochner fibre values. -/
theorem exists_cirSquareRootFibrePriceBandOperator :
    ∃ B : V →L[ℝ] C(Icc j (j+1),Lp ℝ 2 γ), ‖B‖ ≤ (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*K ∧
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc j (j+1), B u ⟨x,hx⟩ = S (L u) x := by
  let b := Real.exp (-Real.sqrt 2)
  have hb : 0 < b := Real.exp_pos _
  have hB (x : ℝ) (hx : x ∈ Ioc j (j+1)) : b ≤ cirPriceBandWeight j x := by
    have hxy : 0 ≤ x-j := sub_nonneg.mpr hx.1.le
    have h1 : x-j ≤ 1 := by linarith only [hx.2]
    have h2 := pow_le_pow_left₀ hxy h1 2
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (by linarith only [h2])))
  have hw : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < cirPriceBandWeight j x := Real.exp_pos _
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  obtain ⟨B,hBnorm,hBRep⟩ := exists_weightedHilbertPriceSobolevBandOperator (H := Lp ℝ 2 γ) hw hp j b hb hB
  refine ⟨B.comp E,(B.opNorm_comp_le E).trans (mul_le_mul hBnorm (norm_cirSquareRootFibrePriceGraphMap_le hν hr j heavy)
    (norm_nonneg _) (by positivity)),fun u => ?_⟩
  exact hBRep (E u)

end DufetelleMath.MathematicalFinance
