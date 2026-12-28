/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantStateGraph

/-! The norm of the constant physical reference state is independent of the price center. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- All translations of the stationary price weight give the same total
price-factor energy mass at a fixed factor weight. -/
theorem cirEnergyMeasure_univ_eq_reference {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) :
    cirEnergyMeasure ν rate j heavy univ = cirEnergyMeasure ν rate 0 heavy univ := by
  let w (k : ℝ) := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight k)
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let η := γ.withDensity (ENNReal.ofReal ∘ σ)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have hI : Integrable (fun y : ℝ => y) γ := by
    simpa only [Real.rpow_one] using
      DufetelleMath.Probability.integrable_gammaMeasure_rpow hν hr (t := 1) (by positivity)
  have hσ : Integrable σ γ := by
    cases heavy
    · exact integrable_const 1
    · exact (integrable_const 1).add hI
  let : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal hσ.2
  change (w j).prod η univ = (w 0).prod η univ
  rw [← univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  congr 1
  rw [withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hw (x : ℝ) : cirPriceBandWeight j x = cirPriceBandWeight 0 (x+ -j) := by
    simp [cirPriceBandWeight,sub_eq_add_neg]
  simp_rw [Function.comp_apply,hw]
  exact lintegral_add_right_eq_self (μ := volume) (fun x => ENNReal.ofReal (cirPriceBandWeight 0 x)) (-j)

/-- The reference state has precisely unit weight in the state coordinate
and zero energy in each derivative coordinate. -/
theorem exists_cirClosedEnergyGraph_reference_norm {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let μ := cirEnergyMeasure ν rate j heavy
    ∃ U : cirClosedEnergyGraph ν rate μ,
      cirClosedEnergyGraph_component ν rate μ 0 U =ᵐ[μ] (1 : (ℝ × ℝ) → ℝ) ∧
      cirClosedEnergyGraph_component ν rate μ 1 U = 0 ∧ cirClosedEnergyGraph_component ν rate μ 2 U = 0 ∧
      ‖U‖ = Real.sqrt ((cirEnergyMeasure ν rate 0 heavy).real univ) := by
  intro μ
  let : IsFiniteMeasure μ := cirEnergyMeasure_finite (lt_trans zero_lt_one hν) hr j heavy
  obtain ⟨U,hS,hX,hY⟩ := exists_cirClosedEnergyGraph_constant_one hν hr j heavy
  refine ⟨U,hS,hX,hY,?_⟩
  let W := EuclideanSpace ℝ (Fin 3)
  let A (i : Fin 3) := cirClosedEnergyGraph_component ν rate μ i
  have hComp (i : Fin 3) : A i U =ᵐ[μ] fun z => U.val z i := by
    let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
    exact P.coeFn_compLpL U.val
  have hX' : A 1 U =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) := hX ▸ Lp.coeFn_zero ℝ 2 μ
  have hY' : A 2 U =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) := hY ▸ Lp.coeFn_zero ℝ 2 μ
  have hV : ∀ᵐ z ∂μ, ‖U.val z‖^2 = (1 : ℝ) := by
    filter_upwards [(hComp 0).symm.trans hS,(hComp 1).symm.trans hX',(hComp 2).symm.trans hY'] with z hz₀ hz₁ hz₂
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hz₀, hz₁, hz₂, Pi.zero_apply, Pi.one_apply]
    norm_num
  have he : ‖U‖^2 = μ.real univ := by
    change ‖U.val‖^2 = μ.real univ
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have hInt : (∫ z, inner ℝ (U.val z) (U.val z) ∂μ) = ∫ _ : ℝ × ℝ, 1 ∂μ :=
      integral_congr_ae (hV.mono fun z hz => (real_inner_self_eq_norm_sq _).trans hz)
    exact hInt.trans (by simp)
  have he' : ‖U‖ = Real.sqrt (μ.real univ) :=
    (Real.sqrt_sq (norm_nonneg U)).symm.trans (congrArg Real.sqrt he)
  exact he'.trans (congrArg Real.sqrt (by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal (cirEnergyMeasure_univ_eq_reference (lt_trans zero_lt_one hν) hr j heavy)))

end DufetelleMath.MathematicalFinance
