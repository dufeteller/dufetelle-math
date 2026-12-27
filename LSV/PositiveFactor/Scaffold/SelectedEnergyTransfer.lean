/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveEnergyAssembly
import LSV.PositiveFactor.Scaffold.SelectedDerivativeBridge

/-! energy transfer on the actual selected G0 family.
The estimates are stated in terms of the selected periodic densities. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
theorem PositiveInput.periodic_price_root_tail
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀)
    (hHprim : ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (hDer n) w * (F.selected μ I hDer n).curve.density w
        ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ))) ≤ H₀)
    (hXzero : ∀ n w, (hDer n).ellX w = 0)
    (r : ℝ) (hr : 1 < r) (hrν : r < 2*P.nu/(P.nu+P.gstar))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := F.selected μ I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      let F := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
      ∃ j₀, ∀ j ≥ j₀,
        let k := Q.subsequence j
        let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
        let L := F.limit k
        let R := F.dissipation k
        let Dx := fun w => rootGradient (1/r) (L.density w) (F.weakGradientFamily.price k w)
        (∫ t in δ..A.T,∫ z, |Dx (t,z)|^r ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B := by
  intro G
  let β := r/(2-r)
  obtain ⟨hr2,hrβ,hβg,hβν⟩ := root_exponents P.nu P.gstar r (le_max_left _ _) P.threshold hr hrν
  have hβ : 1 < β := hr.trans hrβ
  have hβg' : β*(P.gamma+P.omega) < P.nu :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 (P.gamma+P.omega)) (by linarith : 0 ≤ β)).trans_lt hβg
  obtain ⟨Qx,hQx,hxm⟩ := F.periodic_conditional_tail μ I hDer β hβ hβg'
  obtain ⟨Cs,hCs,hscore⟩ := (F.coefficients 0).scalarClassicalDensity_uniform_scores
    A.T_pos A.K r A.K_nonneg (by linarith) A.D A.DD A.measurable_D A.measurable_DD
    A.derivative_bounds A.weak
  let J := Cs*(1+(1/δ)^(r/2))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨_,_,E,_,_,hE,hen⟩ :=
    F.periodic_energy_tail μ I hDer H₀ hH₀ hHprim hXzero δ hδ hδT
  let Bx := (1/r)^r*(3:ℝ)^r*(J*(A.T-δ)+2*Qx^(1-r/2)*(A.T-δ+E/A.amin))
  have hdur : 0 ≤ A.T-δ := sub_nonneg.mpr hδT.le
  have hmin := A.amin_pos
  have hBx : 0 ≤ Bx := by dsimp [Bx]; positivity
  refine ⟨Bx,hBx,?_⟩
  intro n Q d F
  obtain ⟨jx,hjx⟩ := hxm n
  obtain ⟨je,hje⟩ := hen n
  refine ⟨max jx je,?_⟩
  intro j hj k g L R Dx
  let S := F.systems k
  let hg := d.classicalScalarCurve_profile A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
  have hEn := (hje j ((le_max_right jx je).trans hj)).1
  have hXm := hjx j ((le_max_left jx _).trans hj)
  have ha (t : ℝ) (_ : t∈Icc 0 g.T) (x : ℝ) : A.amin≤g.a (t,x) := by
    have hh := (d.scalarWeakInput_identification A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).1
    change g.a = _ at hh
    rw [hh]
    exact ((originalLocalVarianceApproximation_properties A.T A.amin A.amax A.K
      A.amin_pos A.amin_le_amax A.K_nonneg A.a A.D A.DD A.measurable_a A.measurable_D
      A.measurable_DD A.bounds A.derivative_bounds A.weak).2.2.1 k _).1
  have hx : ∀ᵐ t ∂activeTimeMeasure g.T,
      0 ≤ S.priceRootInverseMoment L r t ∧ S.priceRootInverseMoment L r t ≤ Qx := by
    filter_upwards [hXm, Measure.ae_ae_of_ae_prod (S.actual_density_active_rect_L1 L).2.1,
      S.actualPriceWeight_positive hg L] with t ht hp hm
    have hh := ht.2.2.2.1
    change (∫ z, ((S.actualPriceWeight L (t,z))⁻¹)^β*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ Qx at hh
    have he : S.priceRootInverseMoment L r t =
        ∫ z, ((S.actualPriceWeight L (t,z))⁻¹)^β*L.density (t,z)
          ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
      unfold ClassicalSelectedFiniteDensitySequence.priceRootInverseMoment
      apply integral_congr_ae
      filter_upwards [hm] with z hz
      rw [Real.rpow_neg_eq_inv_rpow, mul_comm]
    exact ⟨integral_nonneg_of_ae (by
      filter_upwards [hp,hm] with z hzp hzm
      exact mul_nonneg hzp (Real.rpow_nonneg hzm.le _)),he.trans_le hh⟩
  have hJb (t : ℝ) (ht : t ∈ Ioc δ A.T) : S.scalarScorePowerMoment r t ≤ J := by
    have hh := hscore k 1 (by norm_num) (clippedInitialLaw μ n) t ⟨hδ.trans ht.1,ht.2⟩
    change S.scalarScorePowerMoment r t ≤ Cs*(1+(1/t)^(r/2)) at hh
    have hrt := Real.rpow_le_rpow (one_div_nonneg.mpr (hδ.trans ht.1).le)
      (one_div_le_one_div_of_le hδ ht.1.le) (by linarith : 0 ≤ r/2)
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrt) hCs.le)
  have hxb := R.actual_weak_price_root_time_estimate hg (F.weakGradientFamily.price k)
    (F.weakGradientFamily.weak_price k) (F.weakGradientFamily.zero_price k)
    (F.weakGradientFamily.fisher k) r hr hr2 A.amin A.amin_pos ha δ Qx J E hδ hδT hQx hx
    hJb hEn
  exact hxb

/-- Transfer the actual factor energy to each exterior curve (fixed n).
The coefficient limit energy is obtained only after the exterior extraction. -/
theorem PositiveInput.selected_factor_energy_tail
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀)
    (hHprim : ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (hDer n) w * (F.selected μ I hDer n).curve.density w
        ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ))) ≤ H₀)
    (hXzero : ∀ n w, (hDer n).ellX w = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) :
    let G := F.selected μ I hDer
    let pn := fun n => (G n).curve.density
    let c := fun n w => ((F.coefficients n).eta (w.1,w.2.2))⁻¹^2*pn n w
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∃ D : FactorDerivative A.T δ (pn n) (c n),
      (∫ w, (D.field w)^2/c n w ∂(volume.restrict (Icc δ A.T)).prod volume) ≤ B := by
  intro G pn c
  obtain ⟨_,_,B,_,_,hB,hbudget⟩ := F.periodic_energy_tail μ I hDer H₀ hH₀ hHprim hXzero δ hδ hδT
  refine ⟨B,hB,?_⟩
  intro n
  let d := F.coefficients n
  let Q := (G n).curve
  let E := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
  obtain ⟨j₀,hj⟩ := hbudget n
  have he : ∀ᶠ j in atTop, (∫ t in δ..d.T, (E.dissipation (Q.subsequence j)).timeEnergy t) ≤ B :=
    (eventually_ge_atTop j₀).mono (fun j hj₀ => (hj j hj₀).1)
  exact positive_selected_factor_derivative d A.T_pos (clippedInitialLaw μ n)
    (positive_clipped_gaussian μ I.factor_pos n) Q δ hδ hδT B he

/-- Only the price root is needed at this stage. The physical factor root
uses the limiting energy, not an approximating inverse physical variance. -/
theorem PositiveInput.selected_price_root_tail
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀)
    (hHprim : ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (hDer n) w * (F.selected μ I hDer n).curve.density w
        ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ))) ≤ H₀)
    (hXzero : ∀ n w, (hDer n).ellX w = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T)
    (r : ℝ) (hr : 1 < r) (hrν : r < 2*P.nu/(P.nu+P.gstar)) :
    let G := F.selected μ I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      ∃ D : RootDerivative A.T δ r (G n).curve.density (1,0),
      (∫ w, |D.field w|^r ∂(volume.restrict (Icc δ A.T)).prod volume) ≤ B := by
  intro G
  obtain ⟨hr2,_,_,_⟩ := root_exponents P.nu P.gstar r (le_max_left _ _) P.threshold hr hrν
  obtain ⟨B,hB,hbudget⟩ := F.periodic_price_root_tail μ I hDer H₀ hH₀ hHprim hXzero r hr hrν δ hδ hδT
  refine ⟨B,hB,?_⟩
  intro n
  let d := F.coefficients n
  let Q := (G n).curve
  let m := clippedInitialLaw μ n
  let E := d.periodicEntropyFamily A.T_pos 1 (by norm_num) m
  let Dx := fun k w => rootGradient (1/r) ((E.limit k).density w) (E.weakGradientFamily.price k w)
  obtain ⟨j₀,hj⟩ := hbudget n
  exact positive_selected_root_derivative d A.T_pos m Q r δ hr hδ hδT (1,0) (Or.inl rfl) Dx
    (fun k => E.weakGradientFamily.roots k r hr hr2) B hB j₀ hj

end
end LSV.PositiveFactor.Scaffold
