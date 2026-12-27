/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveWeakDerivatives
import LSV.PositiveFactor.Scaffold.SelectedOccupationBudgets
import LSV.StrongExistence.PositiveApproximationMarginal
import LSV.StrongExistence.LocalInverseFibreBudget

/-! Uniform timewise variance moments on the exterior family of the
positive-factor construction, for Lemma 15.3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.PositiveFactor.Scaffold

open LSV.Heston LSV.HestonPreparation

/-- The selected exterior approximations have the inverse variance
budget at every time. The exponent is limited by the actual variance
shape `gamma`, without a separate inverse factor moment of order β. -/
theorem PositiveInput.selected_inverse_variance_timewise
    {A : LocalVariance} {P : PositiveParameters}
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (β : ℝ) (hβ : 0 ≤ β) (hβν : β * P.gamma < P.nu) :
    let G := F.selected μ I F.sourceDerivatives
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 A.T,
      let m := ((G n).curve.law t : Measure (ℝ × ℝ))
      let V := fun z => Real.exp ((F.coefficients n).ell (t,z))
      Integrable (fun z => (V z)⁻¹ ^ β) m ∧
        (∫ z, (V z)⁻¹ ^ β ∂m) ≤ B := by
  intro G
  let r := β * P.mMinus
  let s := -(β * P.gamma)
  let C := Real.exp (β * P.logLower)
  obtain ⟨B,hB,hb⟩ := F.selected_signed_moments μ I F.sourceDerivatives r
    (by dsimp [r]; linarith [P.nu_gt_one,mul_nonneg hβ P.mMinus_nonneg])
  obtain ⟨D,hD,hd⟩ := F.selected_signed_moments μ I F.sourceDerivatives s (by dsimp [s]; linarith)
  refine ⟨C * (B + D),by dsimp [C]; positivity,?_⟩
  intro n t ht m V
  let g := fun z : ℝ × ℝ => Real.exp (r*z.2)
  let h := fun z : ℝ × ℝ => Real.exp (s*z.2)
  let f := fun z : ℝ × ℝ => (V z)⁻¹ ^ β
  obtain ⟨hgi,hgb⟩ := hb n t ht
  obtain ⟨hhi,hhb⟩ := hd n t ht
  have hgi' : Integrable g m := hgi
  have hhi' : Integrable h m := hhi
  have hf : Measurable f := ((((F.coefficients n).ell_measurable.comp
    (measurable_const.prodMk measurable_id)).exp).inv).pow_const β
  have hdom (z : ℝ × ℝ) : f z ≤ C * (g z + h z) := by
    change (Real.exp ((F.coefficients n).ell (t,z)))⁻¹ ^ β ≤ _
    rw [← Real.exp_neg]
    apply positive_asymmetric_power_envelope _ _ _ _ _ _ hβ
    change -F.logV (t,z) ≤ P.logLower + P.mMinus * max z.2 0 + P.gamma * max (-z.2) 0
    linarith only [(F.logV_bounds t ht z.1 z.2).1]
  have hi : Integrable (fun z => C * (g z + h z)) m := (hgi'.add hhi').const_mul C
  have hfi : Integrable f m := hi.mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun z => by
      change ‖f z‖ ≤ _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) _)]
      exact hdom z))
  refine ⟨hfi,(integral_mono hfi hi hdom).trans ?_⟩
  rw [integral_const_mul, integral_add hgi' hhi']
  exact mul_le_mul_of_nonneg_left (add_le_add hgb hhb) (Real.exp_pos _).le

/-- The uniform timewise inverse-variance estimate supplies the weighted
conditional fibre budget in Lemma 15.3 on exactly the outer densities
and their scalar marginals. It holds simultaneously for all indices,
so every refinement of the selected subsequence retains the bound. -/
theorem PositiveInput.selected_inverse_fibre_timewise
    {A : LocalVariance} {P : PositiveParameters}
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (β δ R : ℝ) (hβ : 1 < β) (hβν : β * P.gamma < P.nu)
    (hδ : 0 < δ) (hR : 0 < R) :
    let G := F.selected μ I F.sourceDerivatives
    let J := Ioc (-R) R
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioc δ A.T),
      let p := fun z => (G n).curve.density (t,z)
      let V := fun z => Real.exp ((F.coefficients n).ell (t,z))
      let q := fun x => ∫ y, p (x,y)
      let N := Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p (fun z => (V z)⁻¹) q
      (∫⁻ x, ENNReal.ofReal (N x) ^ β ∂(volume.restrict J).withDensity (ENNReal.ofReal ∘ q)) ≤ B := by
  intro G J
  obtain ⟨B,hB,hInv⟩ := F.selected_inverse_variance_timewise μ I β (zero_lt_one.trans hβ).le hβν
  obtain ⟨c,_,hc,_,hLower⟩ := F.selected_price_marginals_local_bounds μ I δ R hδ hR
  refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,fun n => ?_⟩
  let Q := (G n).curve
  have hsub : Ioc δ A.T ⊆ Icc (0 : ℝ) A.T := fun t ht => ⟨(hδ.trans ht.1).le,ht.2⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hLower,
    ae_restrict_of_ae_restrict_of_subset hsub Q.density_slices,
    ae_restrict_of_ae_restrict_of_subset hsub Q.integrable.prod_right_ae] with t ht htLow htD hp
  dsimp only
  let p := fun z : ℝ × ℝ => Q.density (t,z)
  let V := fun z : ℝ × ℝ => Real.exp ((F.coefficients n).ell (t,z))
  let q := fun x => ∫ y, p (x,y)
  have hpm : Measurable p := Q.measurable.comp (measurable_const.prodMk measurable_id)
  have hVm : Measurable V := ((F.coefficients n).ell_measurable.comp (measurable_const.prodMk measurable_id)).exp
  have hqm : Measurable q := hpm.stronglyMeasurable.integral_prod_right'.measurable
  have hp0 (z : ℝ × ℝ) : 0 ≤ p z := Q.nonnegative (t,z)
  have hq0 : ∀ᵐ x ∂volume.restrict J, 0 < q x := by
    have hlo := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (htLow.mono (fun x hx => (hx n).1))
    filter_upwards [hlo,ae_restrict_of_ae hp.prod_right_ae] with x hx hxi
    have he := ofReal_integral_eq_lintegral_ofReal hxi (ae_of_all _ (fun y => hp0 (x,y)))
    change c ≤ ∫⁻ y, ENNReal.ofReal (p (x,y)) at hx
    rw [← he] at hx
    exact ENNReal.ofReal_pos.mp (hc.trans_le hx)
  obtain ⟨hI,hIB⟩ := hInv n t (hsub ht)
  let f := fun z : ℝ × ℝ => (V z)⁻¹ ^ β
  have hfm : Measurable f := hVm.inv.pow_const β
  have hf0 (z : ℝ × ℝ) : 0 ≤ f z := Real.rpow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) _
  have hbudget :
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (p z) * ENNReal.ofReal ((V z)⁻¹) ^ β) ≤ ENNReal.ofReal B := by
    have hpow (z : ℝ × ℝ) : ENNReal.ofReal ((V z)⁻¹) ^ β = ENNReal.ofReal (f z) :=
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (zero_lt_one.trans hβ).le
    simp_rw [hpow]
    calc
      _ = ∫⁻ z, ENNReal.ofReal (f z) ∂(volume.withDensity (fun z => ENNReal.ofReal (p z))) :=
        (lintegral_withDensity_eq_lintegral_mul (volume : Measure (ℝ × ℝ))
          hpm.ennreal_ofReal hfm.ennreal_ofReal).symm
      _ ≤ _ := by
        rw [← htD, ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hf0)]
        exact ENNReal.ofReal_le_ofReal hIB
  exact (local_conditional_inverse_power_bound J p V q hpm hVm hqm
    (fun z => (Real.exp_pos _).le) (ae_of_all _ hp0) hp
    (ae_of_all _ (fun _ => rfl)) hq0 β hβ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)).trans hbudget

end LSV.PositiveFactor.Scaffold
