/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.ActualWeakPriceCentering
import LSV.StrongExistence.LocalWeakMoment
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The weak moment identity on the exact periodic density entering the
entropy, with no derivative of the conditional moment presumed. -/

open MeasureTheory Set Filter
open scoped ContDiff
set_option autoImplicit false

namespace LSV

/-- A periodic weak identity localizes to any translated interval that
lies inside the cell. The tests vanish at the endpoints of the cell. -/
theorem HasPeriodicIntervalWeakDerivative.on_shifted_interval
    {L : ℝ} {f D : ℝ → ℝ} (h : HasPeriodicIntervalWeakDerivative L f D)
    {l r a : ℝ} (hl : 0 ≤ l+a) (hr : r+a ≤ L) :
    HasWeakScalarDerivativeOnInterval (fun x => f (x+a)) (fun x => D (x+a)) l r := by
  let e := fun x : ℝ => x+a
  have he : MeasurableEmbedding e := (Homeomorph.addRight a).measurableEmbedding
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume a
  have hsub : Ioo l r ⊆ e ⁻¹' Icc 0 L := by
    intro x hx
    exact ⟨hl.trans (add_le_add_left hx.1.le a), (add_le_add_left hx.2.le a).trans hr⟩
  have hI {v : ℝ → ℝ} (hv : IntegrableOn v (Icc 0 L)) :
      LocallyIntegrableOn (fun x => v (x+a)) (Ioo l r) volume :=
    (((hmp.integrableOn_comp_preimage he).mpr hv).mono_set hsub).locallyIntegrableOn
  refine ⟨hI h.1,hI h.2.1,?_⟩
  intro φ hφ
  let ψ := fun y : ℝ => φ (y-a)
  have hc : ContDiff ℝ ∞ ψ := φ.property.1.comp (contDiff_id.sub contDiff_const)
  have hder (y : ℝ) : deriv ψ y = deriv (φ : ℝ → ℝ) (y-a) :=
    deriv_comp_sub_const _ _ _
  have hz (y : ℝ) (hy : y-a ∈ tsupport (φ : ℝ → ℝ)) : y ∈ Ioo 0 L := by
    have hh := hφ hy
    exact ⟨hl.trans_lt (by linarith only [hh.1]), (by linarith only [hh.2] : y < r+a).trans_le hr⟩
  have hzero (y : ℝ) (hy : y ∉ Ioo 0 L) : ψ y = 0 := by
    change φ (y-a) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hz y h))
  have hDz (y : ℝ) (hy : y ∉ Ioo 0 L) : deriv ψ y = 0 := by
    rw [hder]
    exact image_eq_zero_of_notMem_tsupport (fun hh => hy (hz y (tsupport_deriv_subset hh)))
  have ht := h.2.2 ψ hc (by rw [hzero L (fun h => (lt_irrefl L) h.2),hzero 0 (fun h => (lt_irrefl 0) h.1)])
  have hD₁ : (∫ x in Icc 0 L, D x*ψ x) = ∫ x, D x*ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hzero x (fun h => hx (Ioo_subset_Icc_self h)),mul_zero])
  have hf₁ : (∫ x in Icc 0 L, f x*deriv ψ x) = ∫ x, f x*deriv ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hDz x (fun h => hx (Ioo_subset_Icc_self h)),mul_zero])
  rw [hD₁,hf₁] at ht
  rw [← integral_add_right_eq_self (fun x => D x*ψ x) (μ := volume) a,
    ← integral_add_right_eq_self (fun x => f x*deriv ψ x) (μ := volume) a] at ht
  simpa only [ψ,hder,add_sub_cancel_right] using ht

end LSV

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The price derivative of the uncalibrated conditional moment, along
the same time slices as the actual calibrated quotient identities. -/
theorem actual_conditional_moment_periodic_weak
    (L : S.StrongDensityLimit) (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      HasPeriodicIntervalWeakDerivative g.initial.Lx
        (fun x => S.rawVarianceMoment L (t,x)/g.q (t,x))
        (fun x => (S.rawVarianceMomentDerivative L D (t,x)*g.q (t,x) -
          S.rawVarianceMoment L (t,x)*g.qx (t,x))/(g.q (t,x))^2) := by
  obtain ⟨c,_,hc,_,hcb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx
    g.initial.hLx g.q g.continuous_q g.positive_q g.periodic_q
  filter_upwards [S.actual_calibrated_price_weak_fibres L D hw,
    ae_restrict_mem measurableSet_Ioc] with t hD ht
  have hq := periodic_interval_weak_of_smooth g.initial.Lx g.initial.hLx
    (fun x => g.q (t,x)) (fun x => g.qx (t,x)) (g.smooth_q_slice t)
    (g.q_slice_derivative t) (by simpa only [zero_add] using g.periodic_q t 0)
  exact hD.1.div hq g.initial.hLx c hc
    (ae_of_all _ (fun x => (hcb t (Ioc_subset_Icc_self ht) x).1))

end LSV.ClassicalSelectedFiniteDensitySequence

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The weak derivative splits into the centered score and the price
source for the original variance. Both are evaluated on the same density. -/
theorem actual_conditional_moment_periodic_centered
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      HasPeriodicIntervalWeakDerivative g.initial.Lx
        (fun x => g.limitConditionalMoment L.density (t,x))
        (fun x => g.limitConditionalMoment L.density (t,x) *
          (S.rawPriceDerivativeMean L D (t,x) - g.qx (t,x)/g.q (t,x) +
            S.limitCovarianceMeanField L (t,x))) := by
  have hM := S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  filter_upwards [S.actual_conditional_moment_periodic_weak L D hw,hw.1.prod_right_ae,
    hw.2.1.prod_right_ae,Measure.ae_ae_of_ae_prod hM,ae_restrict_mem measurableSet_Ioc]
    with t hd hp hD hM ht
  have hbounded (U : ℝ × ℝ → ℝ) (hU : Continuous U) :
      ∃ C, ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly, ‖U z‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hU.continuousOn
    exact ⟨C,(rectangleMeasure_ae_mem _ _).mono (fun z hz => hC z hz)⟩
  let V := (g.coeff t).V
  let Vx := partialX V
  have hVc : Continuous V := (g.coeff t).sV.continuous
  have hVxc : Continuous Vx := (smooth_partialX _ (g.coeff t).sV).continuous
  obtain ⟨c,hc⟩ := hbounded V hVc
  obtain ⟨b,hb⟩ := hbounded Vx hVxc
  have hF := hp.bdd_mul hVxc.aestronglyMeasurable hb
  have hG := hD.bdd_mul hVc.aestronglyMeasurable hc
  refine hd.congr (ae_of_all _ (fun x => rfl)) ?_
  filter_upwards [hF.prod_right_ae,hG.prod_right_ae,hM] with x hf hG hx
  have hq := (g.positive_q t (Ioc_subset_Icc_self ht) x).ne'
  let A := S.rawVarianceMoment L (t,x)
  have hA : A ≠ 0 := by
    intro he
    change 0 < A / g.q (t,x) at hx
    simp [he] at hx
  have hs : S.rawVarianceMomentDerivative L D (t,x) =
      (∫ y in Icc 0 g.initial.Ly, Vx (x,y)*L.density (t,(x,y))) +
      (∫ y in Icc 0 g.initial.Ly, V (x,y)*D (t,(x,y))) := integral_add hf hG
  rw [hs,S.limitCovarianceMeanField_eq_raw L t x hq]
  change _ = (A/g.q (t,x))*((∫ y in Icc 0 g.initial.Ly, V (x,y)*D (t,(x,y)))/A -
    g.qx (t,x)/g.q (t,x) + (∫ y in Icc 0 g.initial.Ly, Vx (x,y)*L.density (t,(x,y)))/A)
  field_simp [hq,hA]
  <;> ring

end LSV.ClassicalSelectedFiniteDensitySequence

namespace LSV

/-- A Borel representative of the raw price derivative can be chosen
to vanish on the same zero set as the original derivative. -/
theorem HasPeriodicSpaceTimeWeakDerivative.measurable_zero_representative
    {T Lx Ly : ℝ} {p D : ℝ × (ℝ × ℝ) → ℝ} {v : ℝ × ℝ}
    (h : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D v) (hp : Measurable p)
    (hz : ∀ w, p w = 0 → D w = 0) :
    ∃ B : ℝ × (ℝ × ℝ) → ℝ, Measurable B ∧
      HasPeriodicSpaceTimeWeakDerivative T Lx Ly p B v ∧
      (∀ w, p w = 0 → B w = 0) ∧
      D =ᵐ[activeRectMeasure T Lx Ly] B := by
  let hd := h.2.1.aestronglyMeasurable
  let B := {w | p w ≠ 0}.indicator (hd.mk D)
  have hB : Measurable B :=
    hd.stronglyMeasurable_mk.measurable.indicator (measurableSet_eq_fun hp measurable_const).compl
  have he : D =ᵐ[activeRectMeasure T Lx Ly] B := by
    filter_upwards [hd.ae_eq_mk] with w hw
    by_cases hw₀ : p w=0
    · simp [B,hw₀,hz w hw₀]
    · simp [B,hw₀,hw]
  refine ⟨B,hB,⟨h.1,h.2.1.congr he,?_⟩,fun w hz => by simp [B,hz],he⟩
  intro φ
  rw [← integral_congr_ae (he.mono (fun w hw => congrArg (fun z : ℝ => z*φ w) hw))]
  exact h.2.2 φ

end LSV
