/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CenteredApproximationPriceMarginal
import LSV.StrongExistence.PeriodicWeakConditionalMoment

/-! Exact identification of the periodic moment and its physical
coordinates on the actual selected density. -/

open MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Factor integration on each price fibre commutes with the exact
centering and the zero extension used by the joint compactness proof. -/
theorem centeredDensity_weighted_price_fibre
    (L : S.StrongDensityLimit) (W : ℝ × (ℝ × ℝ) → ℝ)
    (t x : ℝ) (hx : x+g.initial.Lx/2 ∈ Icc 0 g.initial.Lx) :
    wholeSpaceFactorIntegral (fun z => W z*S.centeredDensity L z) (t,x) =
      ∫ y in Icc 0 g.initial.Ly, W (t,(x,y-g.initial.Ly/2))*L.density (t,(x+g.initial.Lx/2,y)) := by
  let f := fun y => W (t,(x,y))*S.centeredDensity L (t,(x,y))
  let a := g.initial.Lx/2
  let b := g.initial.Ly/2
  change (∫ y, f y) = _
  rw [← integral_sub_right_eq_self (μ := volume) f b]
  have hF : (fun y => f (y-b)) =
      (Icc 0 g.initial.Ly).indicator (fun y => W (t,(x,y-b))*L.density (t,(x+a,y))) := by
    funext y
    change W (t,(x,y-b))* (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
      (fun z => L.density (t,z)) (x+a,y-b+b) = _
    rw [sub_add_cancel]
    by_cases hy : y ∈ Icc 0 g.initial.Ly
    · have hxy : (x+a,y) ∈ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := ⟨hx,hy⟩
      rw [indicator_of_mem hxy,indicator_of_mem hy]
    · have hxy : (x+a,y) ∉ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := fun h => hy h.2
      rw [indicator_of_notMem hxy,indicator_of_notMem hy,mul_zero]
  rw [hF,integral_indicator measurableSet_Icc]

end LSV.ClassicalSelectedFiniteDensitySequence

namespace LSV.OriginalLSVCoefficientValues

/-- The physical numerator in the selected quotient is the raw
periodic variance moment, with the same coefficient and joint density. -/
theorem periodicEntropyFamily_centered_variance_moment
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (n : ℕ) (t x : ℝ) (hx : x ∈ Icc (-driftTorusRadius n) (driftTorusRadius n)) :
    let E := d.periodicEntropyFamily hT lam hlam μ₀
    wholeSpaceFactorIntegral
      (fun w => originalVarianceApproximation d.T n d.ell w *
        d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w) (t,x) =
      (E.systems n).rawVarianceMoment (E.limit n) (t,x+driftTorusRadius n) := by
  intro E
  let g := d.classicalScalarCurve hT n lam hlam μ₀
  let R := driftTorusRadius n
  let p := E.limit n
  let V := originalVarianceApproximation d.T n d.ell
  have hLx : g.initial.Lx / 2 = R := by change 2*R/2=R; ring
  have hLy : g.initial.Ly / 2 = R := by change 2*R/2=R; ring
  have hX : x+g.initial.Lx/2 ∈ Icc 0 g.initial.Lx := by
    rw [hLx]
    change 0 ≤ x+R ∧ x+R ≤ 2*R
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hm := (E.systems n).centeredDensity_weighted_price_fibre p V t x hX
  change _ = _ at hm
  rw [hLx,hLy] at hm
  change wholeSpaceFactorIntegral (fun z => V z*(E.systems n).centeredDensity p z) (t,x) = _
  rw [hm]
  unfold ClassicalSelectedFiniteDensitySequence.rawVarianceMoment periodicVarianceMoment periodicVarianceNumerator
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  have he := (d.rectangleCoefficients_identification n t).2.2.2.1
  change V (t,(x,y-R))*p.density (t,(x+R,y)) = (d.rectangleCoefficients n t).V (x+R,y)*p.density (t,(x+R,y))
  rw [he,((d.periodicCoefficients_identification n t).2.2.2.2.2.1)]
  simp only [R,add_sub_cancel_right,V]

end LSV.OriginalLSVCoefficientValues

namespace LSV

/-- Interior weak derivatives are independent of their representatives
on the interval carrying the test functions. -/
theorem HasWeakScalarDerivativeOnInterval.congr
    {l r : ℝ} {M D N E : ℝ → ℝ} (h : HasWeakScalarDerivativeOnInterval M D l r)
    (hM : M =ᵐ[volume.restrict (Ioo l r)] N) (hD : D =ᵐ[volume.restrict (Ioo l r)] E) :
    HasWeakScalarDerivativeOnInterval N E l r := by
  refine ⟨h.1.congr hM,h.2.1.congr hD,?_⟩
  intro φ hφ
  have hφ₀ : Function.support (φ : ℝ → ℝ) ⊆ Ioo l r := subset_closure.trans hφ
  have hφ₁ : Function.support (deriv (φ : ℝ → ℝ)) ⊆ Ioo l r := support_deriv_subset.trans hφ
  have he (f g H : ℝ → ℝ) (hfg : f =ᵐ[volume.restrict (Ioo l r)] g)
      (hH : Function.support H ⊆ Ioo l r) :
      (∫ x,f x*H x) = ∫ x,g x*H x := by
    have hs (F : ℝ → ℝ) : (∫ x in Ioo l r,F x*H x) = ∫ x,F x*H x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [Function.notMem_support.mp (fun h => hx (hH h)),mul_zero])
    rw [← hs f, ← hs g]
    exact integral_congr_ae (hfg.mono (fun x hx => congrArg (fun z : ℝ => z*H x) hx))
  rw [← he D E φ hD hφ₀,← he M N (deriv (φ : ℝ → ℝ)) hM hφ₁]
  exact h.2.2 φ hφ

namespace OriginalLSVCoefficientValues

/-- The selected periodic moment and the quotient of the same centered
density agree almost everywhere on the centered cell. -/
theorem periodicEntropyFamily_centered_moment_eq
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :
    let E := d.periodicEntropyFamily hT lam hlam μ₀
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    let L := E.limit n
    let p := d.periodicEntropyFamilyDensity hT lam hlam μ₀ n
    let V := originalVarianceApproximation d.T n d.ell
    let a := driftTorusRadius n
    ∀ᵐ t ∂activeTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc (-a) a),
      g.limitConditionalMoment L.density (t,x+a) =
        wholeSpaceFactorIntegral (fun w => V w*p w) (t,x) / wholeSpaceFactorIntegral p (t,x) := by
  intro E g L p V a
  have ha : g.initial.Lx/2 = a := by change 2*a/2=a; ring
  have hna : -g.initial.Lx/2 = -a := by rw [neg_div,ha]
  have he := (E.systems n).centeredDensity_price_marginal L
  have he' : wholeSpaceFactorIntegral p =ᵐ[
      (activeTimeMeasure d.T).prod (volume.restrict (Icc (-a) a))] (fun w => g.q (w.1,w.2+a)) := by
    change wholeSpaceFactorIntegral p =ᵐ[
      (activeTimeMeasure d.T).prod (volume.restrict (Icc (-g.initial.Lx/2) (g.initial.Lx/2)))]
      (fun w => g.q (w.1,w.2+g.initial.Lx/2)) at he
    rwa [hna,ha] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he'] with t ht
  filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with x hqx hx
  have hV := d.periodicEntropyFamily_centered_variance_moment hT lam hlam μ₀ n t x hx
  change (E.systems n).rawVarianceMoment L (t,x+a)/g.q (t,x+a) =
      wholeSpaceFactorIntegral (fun w => V w*p w) (t,x)/wholeSpaceFactorIntegral p (t,x)
  rw [hqx,hV]

/-- On the centered interior the actual quotient of the selected joint
density has the translated weak derivative of the periodic moment. -/
theorem periodicEntropyFamily_centered_moment_local_weak
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (n : ℕ) {l r : ℝ} (hl : -driftTorusRadius n ≤ l) (hr : r ≤ driftTorusRadius n) :
    let E := d.periodicEntropyFamily hT lam hlam μ₀
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    let S := E.systems n
    let L := E.limit n
    let p := d.periodicEntropyFamilyDensity hT lam hlam μ₀ n
    let V := originalVarianceApproximation d.T n d.ell
    let a := driftTorusRadius n
    ∀ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0) →
      ∀ᵐ t ∂activeTimeMeasure d.T,
      HasWeakScalarDerivativeOnInterval
        (fun x => wholeSpaceFactorIntegral (fun w => V w*p w) (t,x) / wholeSpaceFactorIntegral p (t,x))
        (fun x => g.limitConditionalMoment L.density (t,x+a) *
          (S.rawPriceDerivativeMean L D (t,x+a) - g.qx (t,x+a)/g.q (t,x+a) +
            S.limitCovarianceMeanField L (t,x+a))) l r := by
  intro E g S L p V a D hD
  have ha : g.initial.Lx/2 = a := by change 2*a/2=a; ring
  have hna : -g.initial.Lx/2 = -a := by rw [neg_div,ha]
  have hw := S.actual_conditional_moment_periodic_centered
    (d.classicalScalarCurve_profile hT n lam hlam μ₀) L D hD
  have he := S.centeredDensity_price_marginal L
  have he' : wholeSpaceFactorIntegral p =ᵐ[
      (activeTimeMeasure d.T).prod (volume.restrict (Icc (-a) a))] (fun w => g.q (w.1,w.2+a)) := by
    change wholeSpaceFactorIntegral p =ᵐ[
      (activeTimeMeasure d.T).prod (volume.restrict (Icc (-g.initial.Lx/2) (g.initial.Lx/2)))]
      (fun w => g.q (w.1,w.2+g.initial.Lx/2)) at he
    rwa [hna,ha] at he
  have hsub : Ioo l r ⊆ Icc (-a) a := fun x hx => ⟨hl.trans hx.1.le,hx.2.le.trans hr⟩
  filter_upwards [hw,Measure.ae_ae_of_ae_prod he'] with t hw hq
  have hp := hw.on_shifted_interval (a := a) (l := l) (r := r)
    (by linarith only [hl]) (by linarith only [hr,ha])
  apply hp.congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hq,ae_restrict_mem measurableSet_Ioo]
    with x hqx hx
  have hV := d.periodicEntropyFamily_centered_variance_moment hT lam hlam μ₀ n t x (hsub hx)
  change S.rawVarianceMoment L (t,x+a)/g.q (t,x+a) =
      wholeSpaceFactorIntegral (fun w => V w*p w) (t,x)/wholeSpaceFactorIntegral p (t,x)
  rw [hqx,hV]

end OriginalLSVCoefficientValues
end LSV
