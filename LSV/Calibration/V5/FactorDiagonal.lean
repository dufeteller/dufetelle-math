/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FactorSwap

/-!
# Preservation of the price bracket estimate under the factor rotation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (Point Cylinder integral_version martingale_completed)
open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}


open OriginalLSVCoefficientValues
namespace FactorDrivers
variable
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}


theorem difference (S : Solution A B μ Q) (t : Icc (0:ℝ) d.T)
    (x y : ℝ × ℝ) (he : x.2 = y.2) :
    ((coefficients S).priceB (t.val,x) - (coefficients S).priceB (t.val,y))^2 +
    ((coefficients S).priceU (t.val,x) - (coefficients S).priceU (t.val,y))^2 =
    (d.cash S.p (t.val,x)-d.cash S.p (t.val,y))^2 := by
  have hh : d.factorRho (t.val,x) = d.factorRho (t.val,y) := by
    simp only [Data.factorRho,he]
  have hg := d.factorRho_bound t.val t.2 y
  have hn : 0 ≤ 1 - d.factorRho (t.val,y)^2 := by
    nlinarith [sq_abs (d.factorRho (t.val,y)),abs_nonneg (d.factorRho (t.val,y))]
  simp only [coefficients,hh,← sub_mul,mul_pow,Real.sq_sqrt hn]
  ring

theorem compare (h : Selected S) (ha : Autonomous d) (hu : FactorUnique (independent d) μ)
    (hc : relativeCompletedFiltration ν ℱ = ℱ) (hw : BrownianPair d ν ℱ W)
    (hx : Measurable X) (hy : Measurable Y)
    (hX : HasLaw X (S.law : Measure (Paths d.T)) ν)
    (hY : HasLaw Y (S.law : Measure (Paths d.T)) ν)
    (hXa : StronglyAdapted ℱ (fun t o => X o t))
    (hYa : StronglyAdapted ℱ (fun t o => Y o t))
    (hP : Driven S ν ℱ X W) (hQ : Driven S ν ℱ Y W)
    (hinit : ∀ᵐ o ∂ν, X o (origin d) = Y o (origin d)) :
    X =ᵐ[ν] Y := by
  let H := pathHorizon d.T
  let : Fact (0 ≤ H.T) := ⟨d.T_pos.le⟩
  have hn := S.nonexit
  have hd := S.factor_drift ha
  have hi {Z : Ω → Paths d.T} (hz : HasLaw Z (S.law : Measure _) ν) :
      ∀ᵐ o ∂ν, ∀ t, (Z o t).2 ∈ d.I :=
    ae_of_ae_map hz.aemeasurable (hz.map_eq.symm ▸ hn)
  have hj {Z : Ω → Paths d.T} (hz : HasLaw Z (S.law : Measure _) ν) :
      ∀ᵐ o ∂ν, IntegrableOn (fun s => along d d.factorRow.drift s (Z o)) (Ioc 0 d.T) :=
    ae_of_ae_map hz.aemeasurable (hz.map_eq.symm ▸ hd)
  have hstart : ν.map (fun o => (X o (origin d)).2) = (μ : Measure (ℝ × ℝ)).snd := by
    change ν.map (Prod.snd ∘ ((fun z : Paths d.T => z (origin d)) ∘ X)) = _
    rw [← Measure.map_map measurable_snd ((ContinuousMap.measurable_eval _).comp hx),
      ← Measure.map_map (ContinuousMap.measurable_eval _) hx,hX.map_eq,S.initial]
    rfl
  have hfactor := hu ν ℱ (reverse W) X Y (pair_swap hw) hXa hYa (hi hX) (hi hY) (hj hX) (hj hY)
    (scalar hc hw hP) (scalar hc hw hQ) hstart (hinit.mono fun _ he => congrArg Prod.snd he)
  obtain ⟨χ,hχ,hmono,hend,hχX,hχY,hχL⟩ :=
    exists_open_factor_localizers d.T_pos.le ν ℱ X Y hXa hYa d.I d.isOpen (hi hX)
  have hBU := brownian_product_martingale_of_vector_increments ν ℱ _ _ hw.first hw.second
    (fun s t hst => ⟨hw.independent s t hst,hw.increments s t hst⟩)
  refine HasSpecifiedFactorFirstEquations.ae_eq_of_price_bracket_budget (d := H) (hT := d.T_pos)
    (coefficients S) ν ℱ hc X Y hXa hYa _ _ hw.first hw.second
    (fun o => continuous_fst.comp (W o).continuous) (fun o => continuous_snd.comp (W o).continuous)
    hBU hP hQ hinit hfactor χ hχ hmono hend hχX hχY ?_
  intro a b n s t hs _
  have hn' : 0 < (n:ℝ) + 1 := by positivity
  obtain ⟨G,hG',hgood⟩ := h.path_budget hx hy hX hY hfactor s t hs hn'
    (factorDomainCompact_isCompact d.I _) (factorDomainCompact_subset d.isOpen hn')
    (χ n) (H.finite_stoppingTime_measurable ℱ (χ n) (hχ n)) (by
      filter_upwards [hχL n] with o ho u hu' ht
      have aux (Z : Paths d.T) (hz : χ n o ≤ planarPathExit d.T d.T_pos.le (n+1:ℝ) Z) :
          (Z u).1 ∈ Icc (-(n+1:ℝ)) (n+1:ℝ) := by
        have hnorm := norm_le_of_positive_time_before_planar_exit d.T_pos.le u.2 hu' Z
          (r := (n+1:ℝ)) (ht.trans hz)
        rw [show scalarTimeClamp d.T d.T_pos.le u.val = u from
          Subtype.ext (scalarTimeClamp_value _ _ _ u.2)] at hnorm
        exact abs_le.mp ((show |(Z u).1| ≤ ‖Z u‖ from le_max_left _ _).trans hnorm)
      exact ⟨ho u hu' ht,aux _ (hχX n o),aux _ (hχY n o)⟩)
  refine ⟨G,hG',?_⟩
  filter_upwards [hgood,Measure.quasiMeasurePreserving_fst.ae hfactor] with w hw' he
  refine ⟨hw'.1,fun hl => ?_⟩
  let u := scalarTimeClamp d.T d.T_pos.le w.2
  exact (difference S u _ _ (he u)).trans_le (hw'.2 hl)

end FactorDrivers


end
end LSV.Calibration.V5
