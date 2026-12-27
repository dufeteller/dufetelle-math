/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FixedMomentCalibrationLaw
import LSV.StrongExistence.PeriodicTwoDriverRealization
import LSV.StrongExistence.PriceMarginalRepresentative

/-! Conditional calibration on the torus and its invariance on a common
occupation law, as used in Section 15.9. -/

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

namespace LSV

/-- The conditional variance of a torus state, conditioned on its price
circle coordinate at almost every time. -/
def HasTorusConditionalPriceCalibration
    {T Lx Ly : ℝ} (hT : 0 ≤ T) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly))
    (M : ℝ × AddCircle Lx → ℝ) (v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) : Prop :=
  let Z := fun t w => X w (scalarTimeClamp T hT t)
  ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    Integrable (fun w => v (t,Z t w)) μ ∧
    (fun w => M (t,(Z t w).1)) =ᵐ[μ]
      μ[fun w => v (t,Z t w) | MeasurableSpace.comap (fun w => (Z t w).1) inferInstance]

/-- Equality of one-time state laws suffices to transfer the same
specified conditional moment between two stochastic solutions. -/
theorem HasTorusConditionalPriceCalibration.congr_time_laws
    {T Lx Ly : ℝ} (hT : 0 ≤ T)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly)}
    {Y : Ω' → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly)}
    (hX : Measurable X) (hY : Measurable Y)
    (hLaw : ∀ᵐ t ∂volume.restrict (Ioc 0 T), IdentDistrib
      (fun w => X w (scalarTimeClamp T hT t)) (fun w => Y w (scalarTimeClamp T hT t)) μ ν)
    {M : ℝ × AddCircle Lx → ℝ} {v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ}
    (hM : Measurable M) (hv : Measurable v) (h : HasTorusConditionalPriceCalibration hT μ X M v) :
    HasTorusConditionalPriceCalibration hT ν Y M v := by
  filter_upwards [h,hLaw] with t ht he
  let eval (P : C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly)) := P (scalarTimeClamp T hT t)
  have heval : Measurable eval := ContinuousMap.measurable_eval _
  exact conditionalMean_of_identDistrib (heval.comp hX) (heval.comp hY) he
    Prod.fst measurable_fst (fun z => v (t,z)) (hv.comp (measurable_const.prodMk measurable_id))
    (fun x => M (t,x)) (hM.comp (measurable_const.prodMk measurable_id)) ht

/-- Equality of path laws gives equality of the one-time laws in the
conditional-mean transfer. -/
theorem HasTorusConditionalPriceCalibration.congr_path_law
    {T Lx Ly : ℝ} (hT : 0 ≤ T)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly)}
    {Y : Ω' → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly)}
    (hX : Measurable X) (hY : Measurable Y) (hLaw : IdentDistrib X Y μ ν)
    {M : ℝ × AddCircle Lx → ℝ} {v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ}
    (hM : Measurable M) (hv : Measurable v) (h : HasTorusConditionalPriceCalibration hT μ X M v) :
    HasTorusConditionalPriceCalibration hT ν Y M v :=
  h.congr_time_laws hT hX hY
    (ae_of_all _ (fun t => hLaw.comp (ContinuousMap.measurable_eval (scalarTimeClamp T hT t)))) hM hv

/-- Once one-time laws agree, the two conditional moment versions agree
on occupation along either solution, for almost every path and time. -/
theorem torus_conditional_moments_agree_on_occupation
    {T Lx Ly : ℝ} (hT : 0 ≤ T)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly)}
    {Y : Ω' → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly)}
    (hX : Measurable X) (hY : Measurable Y)
    (hLaw : ∀ᵐ t ∂volume.restrict (Ioc 0 T), IdentDistrib
      (fun w => X w (scalarTimeClamp T hT t)) (fun w => Y w (scalarTimeClamp T hT t)) μ ν)
    {M N : ℝ × AddCircle Lx → ℝ} {v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ}
    (hM : Measurable M) (hN : Measurable N) (hv : Measurable v)
    (h₁ : HasTorusConditionalPriceCalibration hT μ X M v)
    (h₂ : HasTorusConditionalPriceCalibration hT ν Y N v) :
    ∀ᵐ w ∂ν, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      M (t,(Y w (scalarTimeClamp T hT t)).1) = N (t,(Y w (scalarTimeClamp T hT t)).1) := by
  have h₁' := h₁.congr_time_laws hT hX hY hLaw hM hv
  let κ := volume.restrict (Ioc 0 T)
  let Z := fun w : ℝ × Ω' => (w.1,(Y w.2 (scalarTimeClamp T hT w.1)).1)
  have hZ : Measurable Z := by
    have hc : Continuous (Function.uncurry (fun (P : C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly))
        (t : Icc (0 : ℝ) T) => P t)) := continuous_eval
    have ht := (scalarTimeClamp T hT).continuous.measurable.comp (measurable_fst : Measurable (@Prod.fst ℝ Ω'))
    have hp := (hY.comp measurable_snd).prodMk ht
    exact measurable_fst.prodMk (hc.measurable.comp hp).fst
  have he : ∀ᵐ t ∂κ, ∀ᵐ w ∂ν, M (Z (t,w)) = N (Z (t,w)) := by
    filter_upwards [h₁',h₂] with t h₁' h₂
    exact h₁'.2.trans h₂.2.symm
  have hp := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hM.comp hZ) (hN.comp hZ))).2 he
  exact Measure.ae_ae_of_ae_prod
    (p := fun z : Ω' × ℝ => M (Z (z.2,z.1)) = N (Z (z.2,z.1)))
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)

/-- The periodic price row for a specified conditional variance on the price circle. -/
def torusFixedMomentLogPrice {Lx Ly : ℝ} (a M : ℝ × AddCircle Lx → ℝ)
    (v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hv : Measurable v) : TorusTwoDriverCoefficients Lx Ly where
  drift := fun z => -(a (z.1,z.2.1)*v z/M (z.1,z.2.1))/2
  diffusion₁ := fun z => Real.sqrt (a (z.1,z.2.1)*v z/M (z.1,z.2.1))
  diffusion₂ := fun _ => 0
  drift_measurable := by fun_prop
  diffusion₁_measurable := by fun_prop
  diffusion₂_measurable := measurable_const

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option maxHeartbeats 3200000 in
/-- Occupation-almost-everywhere equality of all three coefficient fields
preserves the original integral witnesses and changes only the filtration's
relative completion. -/
theorem HasTorusTwoDriverCoordinate.congr_at_occupation
    {Lx Ly L : ℝ} (c e : TorusTwoDriverCoefficients Lx Ly)
    (i : AddCircle Lx × AddCircle Ly → AddCircle L)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)}
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    {U V : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U) (hV : FiniteHorizonBrownian d.T hT.le μ ℱ V)
    (hUc : ∀ w, Continuous (U · w)) (hVc : ∀ w, Continuous (V · w))
    (h : d.HasTorusTwoDriverCoordinate hT.le c i μ ℱ X U V)
    (he : ∀ᵐ w ∂μ, ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      let z := (s,X w (scalarTimeClamp d.T hT.le s))
      c.drift z = e.drift z ∧ c.diffusion₁ z = e.diffusion₁ z ∧ c.diffusion₂ z = e.diffusion₂ z) :
    d.HasTorusTwoDriverCoordinate hT.le e i μ (relativeCompletedFiltration μ ℱ) X U V := by
  let ℱc := relativeCompletedFiltration μ ℱ
  let ν := volume.restrict (Ioc 0 d.T)
  let A (g : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (t : Icc (0 : ℝ) d.T) (w : Ω) :=
    g (t.val,X w t)
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t => (hX t).stronglyMeasurable
  have hp (g : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (hg : Measurable g) :
      IsStronglyProgressive ℱ (A g) := by
    have H := hXa.isStronglyProgressive_of_continuous (fun w => (X w).continuous)
    intro t
    exact (hg.comp ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (H t).measurable)).stronglyMeasurable
  obtain ⟨J,K,hJ,hK,hEq⟩ := h
  have hEqI (g g' : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ)
      (hg : ∀ᵐ w ∂μ, ∀ᵐ s ∂ν, g (s,X w (scalarTimeClamp d.T hT.le s)) =
        g' (s,X w (scalarTimeClamp d.T hT.le s))) :
      ∀ᵐ w ∂μ, (fun s => d.progressiveRealExtension hT.le (A g) s w) =ᵐ[ν]
        fun s => d.progressiveRealExtension hT.le (A g') s w := by
    filter_upwards [hg] with w hw
    filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with s hs hst
    simpa only [progressiveRealExtension,A,scalarTimeClamp_value d.T hT.le s (Ioc_subset_Icc_self hst)] using hs
  have hJc := hJ.relativeCompleted (hT := hT) hU hUc (hp _ c.diffusion₁_measurable)
  have hKc := hK.relativeCompleted (hT := hT) hV hVc (hp _ c.diffusion₂_measurable)
  have hJ' := hJc.congr_integrand_occupation_ae (relativeCompletedFiltration_idempotent μ ℱ)
    (d.progressiveRealExtension_measurable hT.le ℱ _ (hp _ e.diffusion₁_measurable))
    (hEqI _ _ (he.mono fun _ h => h.mono (fun _ hz => hz.2.1)))
  have hK' := hKc.congr_integrand_occupation_ae (relativeCompletedFiltration_idempotent μ ℱ)
    (d.progressiveRealExtension_measurable hT.le ℱ _ (hp _ e.diffusion₂_measurable))
    (hEqI _ _ (he.mono fun _ h => h.mono (fun _ hz => hz.2.2)))
  refine ⟨J,K,hJ',hK',?_⟩
  filter_upwards [hEq,he] with w hw he t
  have hd : (∫ s in Ioc 0 t.val,c.drift (s,X w (scalarTimeClamp d.T hT.le s))) =
      ∫ s in Ioc 0 t.val,e.drift (s,X w (scalarTimeClamp d.T hT.le s)) :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right t.2.2)
      (he.mono fun _ hz => hz.1))
  simpa only [hd] using hw t

/-- Two calibrated torus laws with equal one-time laws can use the same
specified moment in their price equation. -/
theorem torus_price_equation_of_common_time_laws
    {Lx Ly : ℝ} (a : ℝ × AddCircle Lx → ℝ) (ha : Measurable a)
    (M N : ℝ × AddCircle Lx → ℝ) (hM : Measurable M) (hN : Measurable N)
    (v : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (hv : Measurable v)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω')}
    {X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)}
    {Y : Ω' → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)}
    (hX : Measurable X) (hY : ∀ t, Measurable[ℱ t] (fun w => Y w t))
    (hLaw : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T), IdentDistrib
      (fun w => X w (scalarTimeClamp d.T hT.le t)) (fun w => Y w (scalarTimeClamp d.T hT.le t)) μ ν)
    (h₁ : HasTorusConditionalPriceCalibration hT.le μ X M v)
    (h₂ : HasTorusConditionalPriceCalibration hT.le ν Y N v)
    {U V : Icc (0 : ℝ) d.T → Ω' → ℝ}
    (hU : FiniteHorizonBrownian d.T hT.le ν ℱ U) (hV : FiniteHorizonBrownian d.T hT.le ν ℱ V)
    (hUc : ∀ w, Continuous (U · w)) (hVc : ∀ w, Continuous (V · w))
    (hEq : d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a N v ha hN hv) Prod.fst ν ℱ Y U V) :
    d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a M v ha hM hv) Prod.fst ν
      (relativeCompletedFiltration ν ℱ) Y U V := by
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2 (fun t => (hY t).mono (ℱ.le t) le_rfl)
  have he := torus_conditional_moments_agree_on_occupation hT.le hX hYm hLaw hM hN hv h₁ h₂
  apply HasTorusTwoDriverCoordinate.congr_at_occupation (hT := hT)
    _ _ Prod.fst hY hU hV hUc hVc hEq
  exact he.mono (fun _ hw => hw.mono (fun _ ht => by simp only [torusFixedMomentLogPrice,ht,and_self]))

end OriginalLSVCoefficientValues

end LSV
