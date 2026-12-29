/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeightedLaw

/-! Undo the exponential on the sum of the moving reference and a signed pivot trace. -/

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

include hr in
/-- Removing the conjugation on the sum of the reference and the signed
trace gives exactly the original relative law. -/
theorem cirMovingOrbit_density (hj : j = 0) (hb : 1 ≤ b) (ha : 0 ≤ α)
    (u v : H) (hu : ∀ᵐ z ∂μe, u z = Real.exp (α*z.2/2)) :
    (P).withDensity (fun z => ENNReal.ofReal (1 + D[α,ha] v z)) =
      (P).withDensity (fun z => ENNReal.ofReal (D[α,ha] (u+v) z)) := by
  subst j
  have hp := isCIRRegularReference_stationary hν hr 0 hb
  have hm : P ≪ cirEnergyMeasure ν rate 0 false := (hp.pivotData hν hr).1 ⟨0,le_rfl,le_rfl⟩
  apply withDensity_congr_ae
  apply hm.ae_eq
  filter_upwards [hu,Lp.coeFn_add u v,cirPivotInverseTilt_ae hν 0 false α ha v,
    cirPivotInverseTilt_ae hν 0 false α ha (u+v)] with z hz hs hv hw
  rw [hw,hv,hs,Pi.add_apply,hz,mul_add,← Real.exp_add,
    show -α/2*z.2 + α*z.2/2 = 0 by ring,Real.exp_zero]

end DufetelleMath.MathematicalFinance
