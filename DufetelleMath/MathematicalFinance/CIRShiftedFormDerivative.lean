/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialFormDerivative
import DufetelleMath.MathematicalFinance.CIRPriceScoreCorrectionDerivative
import DufetelleMath.MathematicalFinance.CIRPriceAdjointCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Price derivatives of the coefficient-translated physical CIR forms. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirShiftedFormDerivativeGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirShiftedFormDerivativeGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirShiftedFormDerivativeFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)

@[simp] theorem cirPriceShiftCoefficient_zero (b : B) :
    cirPriceShiftCoefficient hν hr j 0 heavy b = b := by
  apply Lp.ext
  simpa only [add_zero,Prod.mk.eta] using cirPriceShiftCoefficient_ae hν hr j 0 heavy b

omit hν hr in
@[simp] theorem cirPriceShiftScoreCorrection_zero :
    cirPriceShiftScoreCorrection ν rate j 0 heavy = 0 := by
  apply Lp.ext
  filter_upwards [cirPriceShiftScoreCorrection_ae (ν := ν) (rate := rate) j 0 heavy,
    Lp.coeFn_zero ℝ ⊤ μe] with z hz h₀
  rw [hz,h₀,add_zero,sub_self,Pi.zero_apply]

end

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "shift(" d "," b ")" => cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j d heavy b
local notation "score(" d "," v "," b ")" => cirPriceShiftTestScore hν hr j d heavy v b

omit [IsLocallyFiniteMeasure μe] in
@[simp] theorem cirPriceShiftTestScore_zero (vertical : Bool) (L : B) :
    score(0, vertical, L) = L := by
  unfold cirPriceShiftTestScore
  cases vertical <;> simp

omit [IsLocallyFiniteMeasure μe] in
/-- A normalized price score differentiates to the physical score
derivative minus the derivative of the localization score. -/
theorem hasDerivAt_cirPriceShiftTestScore_horizontal_zero {L Lₓ : B}
    (hL : HasDerivAt (fun d => shift(d, L)) Lₓ 0) :
    HasDerivAt (fun d => score(d, false, L))
      (Lₓ-cirPriceBandScoreDerivativeCoefficient ν rate j heavy) 0 := by
  simpa only [cirPriceShiftTestScore,Bool.false_eq_true,ite_false,sub_eq_add_neg] using
    hL.fun_add (hasDerivAt_cirPriceShiftScoreCorrection_zero (lt_trans zero_lt_one hν) hr j heavy)

omit [IsLocallyFiniteMeasure μe] in
/-- The normalized vertical score only translates because the factor
density is fixed by horizontal translations. -/
theorem hasDerivAt_cirPriceShiftTestScore_vertical_zero {σ σₓ : B}
    (hσ : HasDerivAt (fun d => shift(d, σ)) σₓ 0) :
    HasDerivAt (fun d => score(d, true, σ)) σₓ 0 := by
  simpa only [cirPriceShiftTestScore,ite_true,add_zero] using hσ

/-- Differentiating the translated local form yields the physical
coefficient derivative with the logarithmic localization correction. -/
theorem hasDerivAt_cirLocalSpatialForm_priceShift_zero
    {a D c L σ q aₓ Dₓ cₓ Lₓ σₓ qₓ : B}
    (ha : HasDerivAt (fun d => shift(d, a)) aₓ 0) (hD : HasDerivAt (fun d => shift(d, D)) Dₓ 0)
    (hc : HasDerivAt (fun d => shift(d, c)) cₓ 0) (hL : HasDerivAt (fun d => shift(d, L)) Lₓ 0)
    (hσ : HasDerivAt (fun d => shift(d, σ)) σₓ 0) (hq : HasDerivAt (fun d => shift(d, q)) qₓ 0) :
    HasDerivAt (fun d => cirLocalSpatialForm hν hr ξ j heavy (shift(d, a)) (shift(d, D)) (shift(d, c))
      (score(d, false, L)) (score(d, true, σ)) (shift(d, q)))
      (cirSpatialFormCoefficientDerivative hν hr ξ j heavy (cirLocalHorizontalFluxCoefficientMap hν hr j heavy)
        (a,D,c) (aₓ,Dₓ,cₓ) L σ (Lₓ-cirPriceBandScoreDerivativeCoefficient ν rate j heavy) σₓ qₓ) 0 := by
  simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero] using
    hasDerivAt_cirLocalSpatialForm_coefficientPaths hν hr ξ j heavy (ha.prodMk (hD.prodMk hc))
      (hasDerivAt_cirPriceShiftTestScore_horizontal_zero hν hr j heavy hL)
      (hasDerivAt_cirPriceShiftTestScore_vertical_zero hν hr j heavy hσ) hq

/-- The complete form obeys the same derivative formula with its full
normalized current, including the gamma moment correction. -/
theorem hasDerivAt_cirLinearizedSpatialForm_priceShift_zero
    {a D c L σ q aₓ Dₓ cₓ Lₓ σₓ qₓ : B}
    (ha : HasDerivAt (fun d => shift(d, a)) aₓ 0) (hD : HasDerivAt (fun d => shift(d, D)) Dₓ 0)
    (hc : HasDerivAt (fun d => shift(d, c)) cₓ 0) (hL : HasDerivAt (fun d => shift(d, L)) Lₓ 0)
    (hσ : HasDerivAt (fun d => shift(d, σ)) σₓ 0) (hq : HasDerivAt (fun d => shift(d, q)) qₓ 0) :
    HasDerivAt (fun d => cirLinearizedSpatialForm hν hr ξ j heavy (shift(d, a)) (shift(d, D)) (shift(d, c))
      (score(d, false, L)) (score(d, true, σ)) (shift(d, q)))
      (cirSpatialFormCoefficientDerivative hν hr ξ j heavy (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy)
        (a,D,c) (aₓ,Dₓ,cₓ) L σ (Lₓ-cirPriceBandScoreDerivativeCoefficient ν rate j heavy) σₓ qₓ) 0 := by
  simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero] using
    hasDerivAt_cirLinearizedSpatialForm_coefficientPaths hν hr ξ j heavy (ha.prodMk (hD.prodMk hc))
      (hasDerivAt_cirPriceShiftTestScore_horizontal_zero hν hr j heavy hL)
      (hasDerivAt_cirPriceShiftTestScore_vertical_zero hν hr j heavy hσ) hq

end

end DufetelleMath.MathematicalFinance
