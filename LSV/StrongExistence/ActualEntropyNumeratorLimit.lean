/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualEntropyRoots
import LSV.StrongExistence.FiniteEntropyWeakPairings
import LSV.Classical.MixedFluxModelIdentity

/-! The limiting signed numerators are forced by the calibrated and raw
weak derivatives of the same selected density. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- Both inverse weights vanish exactly on the same zero-density set. -/
theorem entropy_inverse_weights_zero_iff (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∀ᵐ w ∂μ, (S.limitCenteredPriceInverseDensity L w = 0 ↔ L.density w = 0) ∧
      (S.limitFactorInverseDensity L w = 0 ↔ L.density w = 0) := by
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have he := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hm : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      0 < g.limitConditionalMoment L.density w.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support)
  have hm' : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂μ, 0 < g.limitConditionalMoment L.density (w.1,w.2.1) :=
    (he.symm e).quasiMeasurePreserving.ae hm
  filter_upwards [hm'] with w hw
  have ha := g.positive_a w.1 w.2.1
  have hv := (g.coeff w.1).pV w.2
  have hη : 0 < g.timeEta (w.1,w.2.2) := (g.coeff w.1).peta w.2.2
  have hform : S.limitCenteredPriceInverseDensity L w =
      (g.limitAssociatedVariance ((w.1,w.2.1),w.2.2)/g.limitConditionalMoment L.density (w.1,w.2.1))*
        L.density w/g.a (w.1,w.2.1) := by
    unfold limitCenteredPriceInverseDensity limitCenteredPriceDensity
    unfold ClassicalPeriodicScalarCurve.limitCalibratedFlux ClassicalPeriodicScalarCurve.limitConditionalMoment
      Calibration.flux ClassicalPeriodicScalarCurve.limitAssociatedDensity
    ring
  have hv' : 0 < g.limitAssociatedVariance ((w.1,w.2.1),w.2.2) := hv
  constructor
  · rw [hform,div_eq_zero_iff,mul_eq_zero]
    simp only [ha.ne', (div_pos hv' hw).ne', false_or,or_false]
  · unfold limitFactorInverseDensity ClassicalPeriodicScalarCurve.timeFactorInverseWeight
    rw [mul_eq_zero]
    simp only [inv_eq_zero,pow_ne_zero _ hη.ne',false_or]

namespace DissipationRepresentative

variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Undo the square-root normalization in the two signed fields. The
identity includes the joint set where the density vanishes. -/
theorem full_entropy_numerators (hg : g.SmoothFactorTimeProfile) :
    ∀ᵐ w ∂μ,
      r.fullEntropyPriceField w*Real.sqrt (S.limitCenteredPriceInverseDensity L w) = r.centeredDx w ∧
      r.fullEntropyFactorField w*Real.sqrt (S.limitFactorInverseDensity L w) = r.Dy w := by
  filter_upwards [S.entropy_inverse_weights_zero_iff hg L,
    S.limitCenteredPriceInverseDensity_nonnegative hg L,
    (S.actual_factor_inverse_density_L1 hg L).2.1] with w hzero hx hy
  constructor
  · by_cases h : S.limitCenteredPriceInverseDensity L w = 0
    · simp [h,r.centeredDx_zero_of_inverse_zero w h]
    · unfold fullEntropyPriceField
      exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hx (Ne.symm h)))
  · by_cases h : S.limitFactorInverseDensity L w = 0
    · simp [h,r.zy w (hzero.2.mp h)]
    · unfold fullEntropyFactorField
      exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hy (Ne.symm h)))

/-- The actual finite numerator pairings converge to those of the signed
limit fields. The two integrations by parts use the same selected law. -/
theorem full_entropy_numerator_pairing_limit (hg : g.SmoothFactorTimeProfile)
    (φ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    (Tendsto (fun j => ∫ w, (S.finiteEntropyPriceField (L.index j) w*
      Real.sqrt (S.centeredPriceInverseDensity (L.index j) w))*φ w ∂μ)
      atTop (𝓝 (∫ w, (r.fullEntropyPriceField w*Real.sqrt (S.limitCenteredPriceInverseDensity L w))*φ w ∂μ))) ∧
    (Tendsto (fun j => ∫ w, (S.finiteEntropyFactorField (L.index j) w*
      Real.sqrt (S.factorInverseDensity (L.index j) w))*φ w ∂μ)
      atTop (𝓝 (∫ w, (r.fullEntropyFactorField w*Real.sqrt (S.limitFactorInverseDensity L w))*φ w ∂μ))) := by
  let cφ := (φ : ℝ × (ℝ × ℝ) → ℝ)
  let dxφ := periodicTimeTestDerivative _ _ (1,0) φ
  let dyφ := periodicTimeTestDerivative _ _ (0,1) φ
  have htest {fn : ℕ → ℝ × (ℝ × ℝ) → ℝ} {f : ℝ × (ℝ × ℝ) → ℝ}
      (hfn : ∀ j, Integrable (fn j) μ) (hf : Integrable f μ)
      (ht : Tendsto (fun j => ∫ w, |fn j w-f w| ∂μ) atTop (𝓝 0))
      (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
      Tendsto (fun j => ∫ w, fn j w*F w ∂μ) atTop (𝓝 (∫ w, f w*F w ∂μ)) := by
    obtain ⟨C,hC,hb⟩ := continuous_active_rect_bound g.T g.initial.Lx g.initial.Ly F hF
    exact l1_test_integral_tendsto fn f F C hfn hf hF.aestronglyMeasurable hC hb ht
  have hcx := S.actual_centered_price_fields_L1 hg L
  have hden := S.actual_density_active_rect_L1 L
  have hdx := htest (fun _ => S.centeredPriceDensity_integrable hg _) hcx.1.1 hcx.1.2
    dxφ (periodicTimeTest_derivative_continuous φ (1,0))
  have hB := htest (fun _ => S.centeredPriceShiftFlux_integrable hg _) hcx.2.2.1 hcx.2.2.2
    cφ φ.property.1.continuous
  have hdy := htest (fun _ => S.density_active_rect_integrable _) hden.1 hden.2.2
    dyφ (periodicTimeTest_derivative_continuous φ (0,1))
  have eqX (n : ℕ) :
      (∫ w, (S.finiteEntropyPriceField n w*Real.sqrt (S.centeredPriceInverseDensity n w))*φ w ∂μ)=
        -(∫ w, S.centeredPriceDensity n w*dxφ w ∂μ)-
          (∫ w, (S.centeredPriceShift n w*S.centeredPriceDensity n w)*cφ w ∂μ) := by
    have hh := (S.finiteEntropyPrice_weak hg n).2.2 φ
    have hR := density_sqrt_memLp_two (S.centeredPriceInverseDensity_integrable hg n)
      (S.finiteEntropyPrice_inverseWeight_nonnegative hg n)
    have hN := ((S.finiteEntropyPriceField_memLp n).mul (r := 1) hR).integrable (by norm_num)
    have hiN := periodicTimeTest_product_integrable _ _ _ _ hN _ φ.property.1.continuous
    have hiB := periodicTimeTest_product_integrable _ _ _ _ (S.centeredPriceShiftFlux_integrable hg n)
      _ φ.property.1.continuous
    simp only [Pi.mul_apply] at hiN
    simp only [add_mul] at hh
    rw [integral_add hiN hiB] at hh
    exact (eq_sub_of_add_eq hh)
  have eqX' :
      (∫ w, (r.fullEntropyPriceField w*Real.sqrt (S.limitCenteredPriceInverseDensity L w))*φ w ∂μ)=
        -(∫ w, S.limitCenteredPriceDensity L w*dxφ w ∂μ)-
          (∫ w, (S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)*cφ w ∂μ) := by
    rw [integral_congr_ae ((r.full_entropy_numerators hg).mono (fun w h => congrArg (·*φ w) h.1))]
    have hiD := periodicTimeTest_product_integrable _ _ _ _ r.wx.2.1 _ φ.property.1.continuous
    have hiB := periodicTimeTest_product_integrable _ _ _ _ hcx.2.2.1 _ φ.property.1.continuous
    simp only [centeredDx,sub_mul]
    rw [integral_sub hiD hiB,r.wx.2.2 φ]
  have eqY (n : ℕ) :
      (∫ w, (S.finiteEntropyFactorField n w*Real.sqrt (S.factorInverseDensity n w))*φ w ∂μ)=
        -(∫ w, S.density n w*dyφ w ∂μ) :=
    (S.finiteEntropyFactor_weak hg n).2.2 φ
  have eqY' :
      (∫ w, (r.fullEntropyFactorField w*Real.sqrt (S.limitFactorInverseDensity L w))*φ w ∂μ)=
        -(∫ w, L.density w*dyφ w ∂μ) := by
    rw [integral_congr_ae ((r.full_entropy_numerators hg).mono (fun w h => congrArg (·*φ w) h.2))]
    exact r.wy.2.2 φ
  exact ⟨by simpa only [eqX,eqX'] using hdx.neg.sub hB,
    by simpa only [eqY,eqY'] using hdy.neg⟩

end DissipationRepresentative
end LSV.ClassicalSelectedFiniteDensitySequence
