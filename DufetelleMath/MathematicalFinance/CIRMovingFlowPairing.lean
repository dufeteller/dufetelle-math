/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeightedLaw
import DufetelleMath.MathematicalFinance.CIRMovingUntiltForm
import DufetelleMath.MathematicalFinance.CIRMovingBandForward

/-! Mass and generator observations in the finite weighted references. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate b : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "f" => cirStationaryMassPriceProfile b
local notation "Gen[" ξ "," A "," C "]" => IsCIRMovingBandGenerator hν hr j ξ A C f
local notation "Q[" α "]" => cirMovingWeightedLaw ν rate b α
local notation "D[" α "," ha "]" => cirPivotInverseTilt hν (rate:=rate) j false α ha
local notation "G[" α "," ha "]" => cirEnergyGraph_inverseTilt hν hr j false α ha
local notation "Z" => (ℝ × ℝ)
local notation "P" => cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)
variable {α : ℝ} (hj : j = 0) (hb : 1 ≤ b) (ha : 0 ≤ α)

include hj hb in
theorem cirMovingWeightedLaw_mass (v : H) (w : V) (hw : ∀ᵐ z ∂μe, S w z = f z.1) :
    (∫ z, v z ∂Q[α]) = ⟪v,S (G[α,ha] w)⟫_ℝ := by
  subst j
  have hp := isCIRProbabilityReference_stationary hν hr hb
  have hr' := isCIRRegularReference_stationary hν hr 0 hb
  have hc : P ≪ cirEnergyMeasure ν rate 0 false := (hr'.pivotData hν hr).1 ⟨0,le_rfl,le_rfl⟩
  have hf : Measurable (fun z : Z => ENNReal.ofReal (Real.exp ((-α/2)*z.2))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  unfold cirMovingWeightedLaw
  rw [integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top),cirEnergyGraph_inverseTilt_state,cirPivotInverseTilt_symmetric]
  refine Eq.trans ?_ (cirLightEnergyMeasure_integral_reference hν hr 0
    (cirStationaryPriceDensity b) hp.1 hp.2.1 _ _ hw).2
  apply integral_congr_ae
  filter_upwards [hc.ae_eq (cirPivotInverseTilt_ae hν 0 false α ha v)] with z hz
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,hz]

include hr hj hb in
theorem cirMovingWeightedLaw_integral (v : H) (hv : ∀ᵐ z ∂μe, 0 ≤ v z) (φ : Z → ℝ) :
    (∫ z, φ z ∂(Q[α]).withDensity (fun z => ENNReal.ofReal (v z))) =
      ∫ z, D[α,ha] v z * (f z.1 * φ z) ∂μe := by
  subst j
  have hp := isCIRProbabilityReference_stationary hν hr hb
  let u := cirPivotInverseTilt hν (rate:=rate) 0 false α ha v
  have hu : ∀ᵐ z ∂cirEnergyMeasure ν rate 0 false, 0 ≤ u z := by
    filter_upwards [hv,cirPivotInverseTilt_ae hν 0 false α ha v] with z h hz
    exact (mul_nonneg (Real.exp_pos _).le h).trans_eq hz.symm
  let a := fun z : Z => ENNReal.ofReal (f z.1)
  let d := fun z : Z => ENNReal.ofReal (u z)
  have h₀ : Measurable a :=
    ((contDiff_cirStationaryMassPriceProfile b).continuous.measurable.comp measurable_fst).ennreal_ofReal
  have h₁ : Measurable d := (Lp.stronglyMeasurable u).measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂cirEnergyMeasure ν rate 0 false, (a*d) z < ⊤ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [cirMovingWeightedLaw_density hν hr hb ha,cirPriceGammaLaw,
    cirLightEnergyMeasure_withDensity_price hν hr 0 _ hp.1]
  change (∫ z, φ z ∂((cirEnergyMeasure ν rate 0 false).withDensity a).withDensity d) = _
  rw [← withDensity_mul _ h₀ h₁,
    integral_withDensity_eq_integral_toReal_smul (h₀.mul h₁) ht]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  change (a z * d z).toReal • φ z = u z * (f z.1 * φ z)
  have hn : 0 ≤ f z.1 := div_nonneg (hp.2.1 _) (cirPriceBandWeight_pos 0 _).le
  unfold a d
  rw [ENNReal.toReal_mul,smul_eq_mul,ENNReal.toReal_ofReal hn,ENNReal.toReal_ofReal hz]
  ring

include hj hb in
theorem cirMovingWeightedLaw_test (v : H) (hv : ∀ᵐ z ∂μe, 0 ≤ v z) (φ : Z → ℝ)
    (w : V) (hw : ∀ᵐ z ∂μe, S w z = f z.1 * φ z) :
    (∫ z, φ z ∂(Q[α]).withDensity (fun z => ENNReal.ofReal (v z))) =
      ⟪v,S (G[α,ha] w)⟫_ℝ := by
  rw [cirMovingWeightedLaw_integral hν hr j hj hb ha v hv,cirEnergyGraph_inverseTilt_state,
    cirPivotInverseTilt_symmetric,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw] with z hz
  rw [Real.inner_apply,hz]

end DufetelleMath.MathematicalFinance
