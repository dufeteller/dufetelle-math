/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeightedLaw

/-! Initial state and terminal functional of the weighted moving pricing problem. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate b α : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "P" => cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)
local notation "D[" α "," ha "]" => cirPivotInverseTilt hν (rate:=rate) j false α ha

include hν hr in
theorem cirMovingWeightedLaw_initial (hj : j = 0) (hb : 1 ≤ b) (ha : 0 ≤ α)
    (u : H) (hu : ∀ᵐ z ∂μe, u z = Real.exp (α*z.2/2)) :
    P = (cirMovingWeightedLaw ν rate b α).withDensity (fun z => ENNReal.ofReal (u z)) := by
  subst j
  rw [cirMovingWeightedLaw_density hν hr hb ha]
  have hp := isCIRRegularReference_stationary hν hr 0 hb
  have hm : P ≪ cirEnergyMeasure ν rate 0 false := (hp.pivotData hν hr).1 ⟨0,le_rfl,le_rfl⟩
  symm
  refine Eq.trans (withDensity_congr_ae ?_) withDensity_one
  apply hm.ae_eq
  filter_upwards [hu,cirPivotInverseTilt_ae hν 0 false α ha u] with z hz hv
  rw [hv,hz,← Real.exp_add,show -α/2*z.2 + α*z.2/2 = 0 by ring,Real.exp_zero,ENNReal.ofReal_one]
  rfl

include hν hr in
theorem cirMovingWeightedLaw_terminal (hj : j = 0) (hb : 1 ≤ b) (ha : 0 ≤ α) :
    cirMovingWeightedLaw ν rate b α ≪ μe ∧ ∃ L : H →L[ℝ] ℝ, ∀ v : H,
      Integrable (fun z => v z) (cirMovingWeightedLaw ν rate b α) ∧
        L v = ∫ z, v z ∂cirMovingWeightedLaw ν rate b α := by
  subst j
  have h := cirMovingWeightedLaw_pivot hν hr hb ha
  exact ⟨h.1,h.2.2⟩

end DufetelleMath.MathematicalFinance
