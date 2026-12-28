/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceMultiplierAdjoint
import DufetelleMath.MathematicalFinance.CIRJointCurrentRealization
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Joint multiplier probes for the price and covariance channels. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

section Multipliers

variable {T : ℝ} {s : ℕ}

local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "Θ" => Icc (0 : ℝ) T

/-- At nonpositive factors the value and derivative components are both
extended by zero. No continuity through the boundary is needed. -/
theorem cirJointMultiplier_priceFibre (p : D) (t : Θ) :
    IsCIRPriceFibreMultiplier (cirJointMultiplier false p t) (cirJointMultiplier true p t) := by
  have hd (x y : ℝ) : HasDerivAt (fun r => cirJointMultiplier false p t (r,y))
      (cirJointMultiplier true p t (x,y)) x := by
    by_cases hy : 0 < y
    · exact p.property.2.2.1 0 t x y hy
    have hz (x : ℝ) (dx : Bool) : cirJointMultiplier dx p t (x,y) = 0 :=
      p.property.2.2.2 _ _ _ (le_of_not_gt hy)
    simp_rw [hz]
    exact hasDerivAt_const _ _
  have hb (dx) : IsCIRBoundedMultiplier (cirJointMultiplier dx p t) :=
    ⟨cirJointMultiplier_measurable dx p t,‖p‖,norm_nonneg _,fun z =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero p.val
        (if dx then (0 : Fin (s+1)).succ else 0,t,z)⟩
  refine ⟨hb false,hb true,hd,?_⟩
  intro y
  have he (x : ℝ) := (hd x y).deriv
  suffices hh : ContDiff ℝ 1 (fun r => cirJointMultiplier false p t (r,y)) from
    (hh.continuous_deriv le_rfl).congr he
  by_cases hy : 0 < y
  · have hs : ContDiff ℝ ∞ (fun x : ℝ => cirJointVarianceValue p t (x,y)) :=
      (cirJointVarianceValue_smooth p t).comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => hy)
    exact hs.of_le (by simp)
  have hz (x : ℝ) : cirJointMultiplier false p t (x,y) = 0 :=
    p.property.2.2.2 0 _ _ (le_of_not_gt hy)
  simp_rw [hz]
  exact contDiff_const

theorem cirJointPairMultiplier_priceFibre (hT : 0 ≤ T) (second : Bool) (p : D × D) (t : ℝ) :
    IsCIRPriceFibreMultiplier (cirJointPairMultiplier hT false second p t)
      (cirJointPairMultiplier hT true second p t) :=
  cirJointMultiplier_priceFibre (if second then p.2 else p.1) (projIcc 0 T hT t)

end Multipliers

local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial

theorem IsCIRGeneratorTest.mixed {φ : X} (h : IsCIRGeneratorTest φ) (z : Z) :
    dx (dy φ) z = dy (dx φ) z := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right (by simp)
  have he (v w : Z) : fderiv ℝ (fun x => fderiv ℝ φ x v) z w =
      fderiv ℝ (fderiv ℝ φ) z w v := by
    let P := ContinuousLinearMap.apply ℝ ℝ v
    have H := P.hasFDerivAt.comp z (hD.differentiable (by simp) z).hasFDerivAt
    exact DFunLike.congr_fun H.fderiv w
  unfold cirPricePartial cirFactorPartial
  rw [he,he]
  exact h.1.contDiffAt.isSymmSndFDerivAt (by simp) _ _

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)

/-- The probe is the price derivative or the factor derivative of a
compact test, multiplied by a scalar profile and the joint coefficient. -/
noncomputable def cirJointHorizontalAdjoint (u : V) (P : ℝ → ℝ) (b e v : X) :=
  cirPriceAdjointSum j u (fun z => b z * (P z.1 * v z))
    (fun z => e z * (P z.1 * v z) + b z * (deriv P z.1 * v z + P z.1 * dx v z))

include hν hr in
theorem cirJointHorizontalAdjoint_integral (u : V) {P : ℝ → ℝ} {b e v : X}
    (hP : ContDiff ℝ 1 P) (hb : IsCIRPriceFibreMultiplier b e) (hv : IsCIRGeneratorTest v) :
    Integrable (cirJointHorizontalAdjoint j u P b e v) μ ∧
      (∫ z, cirJointHorizontalAdjoint j u P b e v z ∂μ) = 0 := by
  refine cirPriceAdjointSum_multiplier hν hr j u hb ?_ ?_ ?_ ?_ ?_
  · exact (hP.continuous.comp continuous_fst).mul hv.1.continuous
  · exact (((hP.continuous_deriv le_rfl).comp continuous_fst).mul hv.1.continuous).add
      ((hP.continuous.comp continuous_fst).mul hv.price.1.continuous)
  · exact hv.2.mul_left
  · exact hv.2.mul_left.add hv.price.2.mul_left
  exact fun x y => ((hP.differentiable (by simp)) x).hasDerivAt.mul (hv.price_slice x y)

end DufetelleMath.MathematicalFinance
