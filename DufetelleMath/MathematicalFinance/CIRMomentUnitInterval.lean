/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakScalarUnitIntervalBound
import Foundations.Analysis.LocallyIntegrableWeightedPrice
import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets

/-! Weighted Sobolev control of the original gamma moment on a price band. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem weight_lower_on_unit (j x : ℝ) (hx : x ∈ Ioc j (j+1)) :
    Real.exp (-Real.sqrt 2) ≤ cirPriceBandWeight j x := by
  have h₀ : 0 ≤ x-j := sub_nonneg.mpr hx.1.le
  have h₁ : x-j ≤ 1 := by linarith only [hx.2]
  rw [cirPriceBandWeight,Real.exp_le_exp,neg_le_neg_iff]
  exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (x-j),mul_le_mul_of_nonneg_right h₁ h₀,h₁])

private theorem norm_toLp_eq_sqrt_integral_sq {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  let u := hf.toLp f
  have he : ‖u‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact (hf.coeFn_toLp).mono fun x hx => by
      change u x = f x at hx
      change ⟪u x,u x⟫_ℝ = ‖f x‖^2
      rw [hx,real_inner_self_eq_norm_sq]
  change ‖u‖ = _
  rw [← he,Real.sqrt_sq (norm_nonneg u)]

private theorem sqrt_integral_sq_on_priceBand_le (j : ℝ) (u : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    Real.sqrt (∫ x in j..(j+1), ‖u x‖^2) ≤ (Real.exp (Real.sqrt 2/2))*‖u‖ := by
  let s := Ioc j (j+1)
  let ν := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let μ := volume.restrict s
  let b := ENNReal.ofReal (Real.exp (-Real.sqrt 2))
  have hb₀ : b ≠ 0 := by
    change ENNReal.ofReal (Real.exp (-Real.sqrt 2)) ≠ 0
    simpa using Real.exp_pos (-Real.sqrt 2)
  have hb : b⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hb₀
  have hw : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hm : μ ≤ b⁻¹ • ν :=
    restrict_le_smul_priceDensity hw.measurable measurableSet_Ioc (Real.exp_pos _) (weight_lower_on_unit j)
  let P := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hb hm
  have he := Lp.coeFn_LpToLpOfMeasureLeSMul hb hm u
  have hu : MemLp (fun x => u x) 2 μ := ((Lp.memLp u).smul_measure hb).mono_measure hm
  have hp : P u = hu.toLp (fun x => u x) := Lp.ext (he.trans hu.coeFn_toLp.symm)
  rw [intervalIntegral.integral_of_le (by linarith : j ≤ j+1),← norm_toLp_eq_sqrt_integral_sq hu,← hp]
  have hn := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) hb hm
  refine (P.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hn.trans_eq ?_) (norm_nonneg u))
  change (ENNReal.ofReal (Real.exp (-Real.sqrt 2)))⁻¹.toReal ^ ((1 : ℝ≥0∞)/2).toReal = Real.exp (Real.sqrt 2/2)
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_neg,← Real.exp_mul]
  ring_nf

/-- The normalized gamma moment has a locally absolutely continuous price
representative. Its sup norm on a unit band is controlled by the weighted
state and horizontal jet with a constant independent of the band center. -/
theorem exists_cirNormalizedMoment_unitBandBound {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 u
    let X := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1 u
    ∃ F : ℝ → ℝ, (fun x => M x) =ᵐ[volume] F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
      (∀ᵐ x ∂volume, deriv F x = X x) ∧ ∀ x ∈ Icc j (j+1),
        ‖F x‖ ≤ Real.exp (Real.sqrt 2/2)*(Real.sqrt (1+1/ν)*‖cirClosedEnergyGraph_component ν rate _ 0 u‖+
          ‖cirClosedEnergyGraph_component ν rate _ 1 u‖) := by
  intro M X
  have hw : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < cirPriceBandWeight j x := Real.exp_pos _
  have hM := locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp M)
  have hX := locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp X)
  obtain ⟨F,he,hac,hd,hB⟩ := exists_weakScalar_unitIntervalBound (fun x => M x) (fun x => X x) hM hX
    (fun _ hφ hs => cirClosedEnergyFactorMoment_price_weak hν hr j heavy u hφ hs)
  refine ⟨F,he,hac,hd,?_⟩
  intro x hx
  have hM₂ := memLp_restrict_of_priceDensity hw.measurable measurableSet_Ioc (Real.exp_pos _)
    (weight_lower_on_unit j) (Lp.memLp M)
  have hX₂ := memLp_restrict_of_priceDensity hw.measurable measurableSet_Ioc (Real.exp_pos _)
    (weight_lower_on_unit j) (Lp.memLp X)
  obtain ⟨hMr,hXr⟩ := cirClosedEnergyNormalizedMoments_norm_le hν hr j heavy u
  calc
    _ ≤ Real.sqrt (∫ t in j..(j+1), ‖M t‖^2)+Real.sqrt (∫ t in j..(j+1), ‖X t‖^2) := hB j hM₂ hX₂ x hx
    _ ≤ Real.exp (Real.sqrt 2/2)*‖M‖+Real.exp (Real.sqrt 2/2)*‖X‖ :=
      add_le_add (sqrt_integral_sq_on_priceBand_le j M) (sqrt_integral_sq_on_priceBand_le j X)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hMr (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_left hXr (Real.exp_nonneg _))

end DufetelleMath.MathematicalFinance
