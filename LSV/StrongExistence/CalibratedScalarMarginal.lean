/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ConditionalMultiplier
import LSV.StrongExistence.CalibratedLogPriceIto
import LSV.StrongExistence.LogPriceExpectedTests
import LSV.StrongExistence.ScalarAbsorbingPathUniqueness

/-! Marginal projection of the original calibrated weak SDE. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Calibration is the conditional-mean identity on almost every time
slice. The variance has an actual integrable conditional expectation. -/
def HasConditionalPriceCalibration {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) (μ : Measure Ω) (X : Ω → VectorPath T)
    (M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  let Z := fun s w => X w (scalarTimeClamp T hT s)
  ∀ᵐ s ∂volume.restrict (Ioc 0 T),
    Integrable (fun w => v (s,Z s w)) μ ∧
    (fun w => M (s,(Z s w).1)) =ᵐ[μ]
      μ[fun w => v (s,Z s w) | MeasurableSpace.comap (fun w => (Z s w).1) inferInstance]

/-- Scalar marginal of the continuous log-price of the given weak law. -/
noncomputable def logPriceMarginal {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → VectorPath T) : ℝ → ProbabilityMeasure ℝ :=
  scalarPathMarginal T hT (ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω)
    (fun w => ContinuousMap.fst.comp (X w)))

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The conditional-moment identity projects the instantaneous log variance
to the given local variance, including integrability of the quotient. -/
theorem calibrated_log_variance_condExp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → VectorPath d.T) (hX : ∀ t, Measurable (fun w => X w t))
    (I : Set ℝ) (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ) (hM : Measurable M)
    (hV : ∀ s ∈ Icc 0 d.T, ∀ x y, y ∈ I → 0 < v (s,(x,y)))
    (hCal : HasConditionalPriceCalibration hT.le μ X M v) :
    let Z := fun s w => X w (scalarTimeClamp d.T hT.le s)
    let F := d.progressiveRealExtension hT.le
      (fun t w => calibratedLogPriceVolatility d.a M v (t.val,X w t))
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      Integrable (fun w => (F s w)^2) μ ∧
      μ[fun w => (F s w)^2 | MeasurableSpace.comap (fun w => (Z s w).1) inferInstance]
        =ᵐ[μ] fun w => d.a (s,(Z s w).1) := by
  intro Z F
  filter_upwards [hCal,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hC hs
  have ht : s ∈ Icc 0 d.T := Ioc_subset_Icc_self hs
  let x := fun w => (Z s w).1
  have hx : Measurable x := (hX (scalarTimeClamp d.T hT.le s)).fst
  let m := MeasurableSpace.comap x (inferInstance : MeasurableSpace ℝ)
  have hm : m ≤ mΩ := hx.comap_le
  have hx' : Measurable[m] x := comap_measurable x
  let V := fun w => v (s,Z s w)
  let N := fun w => M (s,x w)
  let A := fun w => d.a (s,x w)
  have hNm : Measurable[m] N := hM.comp (measurable_const.prodMk hx')
  have hAm : Measurable[m] A := d.a_measurable.comp (measurable_const.prodMk hx')
  have hV' : ∀ᵐ w ∂μ, 0 < V w := hPos.mono (fun w hw => hV s ht _ _ (hw _))
  obtain ⟨hN,hR,hRce⟩ := conditional_ratio_of_positive m (mΩ := mΩ) hm μ V N hC.1 hV' hNm hC.2
  have hA (w : Ω) : A w ∈ Icc d.amin d.amax := d.a_bounds s ht _
  have hAI : Integrable (fun w => A w*(V w/N w)) μ :=
    hR.bdd_mul (c := d.amax) (hAm.mono hm le_rfl).aestronglyMeasurable
      (ae_of_all _ (fun w => by rw [Real.norm_of_nonneg (d.amin_pos.le.trans (hA w).1)]; exact (hA w).2))
  have he : (fun w => (F s w)^2) =ᵐ[μ] fun w => A w*(V w/N w) := by
    filter_upwards [hN,hV'] with w hw hv
    change (calibratedLogPriceVolatility d.a M v ((scalarTimeClamp d.T hT.le s).val,Z s w))^2 = _
    rw [scalarTimeClamp_value d.T hT.le s ht,
      calibratedLogPriceVolatility_formula d.a M v _ (d.amin_pos.le.trans (hA w).1) hv.le,
      Real.sq_sqrt (div_nonneg (mul_nonneg (d.amin_pos.le.trans (hA w).1) hv.le) hw.le)]
    change A w * V w / N w = A w * (V w / N w)
    exact mul_div_assoc _ _ _
  refine ⟨hAI.congr he.symm,(condExp_congr_ae he).trans ?_⟩
  have h := condExp_mul_of_stronglyMeasurable_left hAm.stronglyMeasurable hAI hR
  filter_upwards [h,hRce] with w hw he
  calc
    _ = A w * μ[fun w => V w/N w | m] w := hw
    _ = A w := by rw [he,mul_one]

/-- Calibration on the original stochastic basis implies the scalar
Fokker–Planck equation for that very log-price marginal. -/
theorem calibrated_log_price_marginal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (I : Set ℝ) (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ) (hM : Measurable M) (hv : Measurable v)
    (hV : ∀ s ∈ Icc 0 d.T, ∀ x y, y ∈ I → 0 < v (s,(x,y)))
    (hCal : HasConditionalPriceCalibration hT.le μ X M v)
    (W J : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => W w t))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => W w t)
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility d.a M v (t.val,X w t))) J)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift d.a M v) d.T hT.le t.val (X w) + J w t) :
    Continuous (logPriceMarginal hT.le μ X) ∧
      (∀ s : ℝ, (logPriceMarginal hT.le μ X s : Measure ℝ) =
        μ.map (fun w => (X w (scalarTimeClamp d.T hT.le s)).1)) ∧
      HasScalarWeakEquationWithDrift (logPriceMarginal hT.le μ X) d.a (fun z => -d.a z / 2) d.T := by
  let x := fun w : Ω => ContinuousMap.fst.comp (X w)
  have hxa : StronglyAdapted ℱ (fun t w => x w t) := fun t => (hXa t).fst
  have hxm : Measurable x := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hxa t).mono (ℱ.le t)).measurable)
  refine ⟨scalarProcessMarginal_continuous μ hT.le hxm,
    scalarProcessMarginal_toMeasure μ hT.le hxm,?_⟩
  let k := calibratedLogPriceVolatility d.a M v
  let F := d.progressiveRealExtension hT.le (fun t w => k (t.val,X w t))
  let τ := volume.restrict (Ioc 0 d.T)
  let Z := fun s w => X w (scalarTimeClamp d.T hT.le s)
  let V := fun s w => (F s w)^2
  let A := fun s w => d.a (s,(Z s w).1)
  have hk := calibratedLogPriceVolatility_measurable d.a M v d.a_measurable hM hv
  have hprog := adapted_path_coefficient_progressive ℱ X hXa k hk
  have hVm : Measurable (fun z : Ω × ℝ => V z.2 z.1) :=
    ((d.progressiveRealExtension_measurable hT.le ℱ _ hprog).pow_const 2).comp measurable_swap
  have hZm : Measurable (fun z : Ω × ℝ => (Z z.2 z.1).1) :=
    (d.progressiveRealExtension_measurable hT.le ℱ _ (hxa.isStronglyProgressive_of_continuous
      (fun w => (x w).continuous))).comp measurable_swap
  have hAm : Measurable (fun z : Ω × ℝ => A z.2 z.1) :=
    d.a_measurable.comp (measurable_snd.prodMk hZm)
  have hPoint := d.calibrated_log_variance_condExp (hT := hT) μ X
    (fun t => ((hXa t).mono (ℱ.le t)).measurable) I hPos M v hM hV hCal
  change (∀ᵐ s ∂τ, Integrable (V s) μ ∧
    μ[V s | MeasurableSpace.comap (fun w => (Z s w).1) inferInstance] =ᵐ[μ] A s) at hPoint
  have hA (s : ℝ) (hs : s ∈ Ioc 0 d.T) (w : Ω) : 0 ≤ A s w ∧ A s w ≤ d.amax :=
    ⟨d.amin_pos.le.trans (d.a_bounds s (Ioc_subset_Icc_self hs) _).1,
      (d.a_bounds s (Ioc_subset_Icc_self hs) _).2⟩
  have hVint : Integrable (fun z : Ω × ℝ => V z.2 z.1) (μ.prod τ) := by
    apply (integrable_prod_iff' hVm.aestronglyMeasurable).2
    refine ⟨hPoint.mono (fun _ hw => hw.1),?_⟩
    refine (integrable_const d.amax).mono' hVm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hPoint,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs hst
    have hm : MeasurableSpace.comap (fun w => (Z s w).1) inferInstance ≤
        (inferInstance : MeasurableSpace Ω) := (((hxa _).mono (ℱ.le _)).measurable).comap_le
    change ‖∫ w, ‖V s w‖ ∂μ‖ ≤ d.amax
    have hn : (fun w => ‖V s w‖) = V s := funext (fun w => Real.norm_of_nonneg (sq_nonneg (F s w)))
    rw [hn,Real.norm_of_nonneg (integral_nonneg (fun w => sq_nonneg (F s w))),
      ← integral_condExp (μ := μ) (f := V s) hm,integral_congr_ae hs.2]
    exact (integral_mono_ae (integrable_condExp.congr hs.2) (integrable_const d.amax)
      (ae_of_all _ (fun w => (hA s hst w).2))).trans_eq (by simp)
  have hLog : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T, x w t = x w ⟨0,le_rfl,hT.le⟩ + J w t -
      d.bracketDensityPrimitive V t w / 2 := by
    filter_upwards [hEq] with w hw t
    have hh := hw t
    change (X w t).1 = _ + planarPathCoefficientIntegral
      (fun z => -(k z)^2/2) d.T hT.le t.val (X w) + J w t at hh
    rw [log_price_primitive_eq_clock (hT := hT) X k t w] at hh
    change (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + J w t - _/2
    linarith
  apply scalar_weak_equation_of_expected_tests μ hT.le x hxm d.a (fun z => -d.a z/2)
    d.a_measurable (d.a_measurable.neg.div_const 2) d.amax (d.amax/2)
  · intro s hs y
    have hb := d.a_bounds s hs y
    rw [abs_div,abs_neg,abs_of_nonneg (d.amin_pos.le.trans hb.1),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨hb.2,div_le_div_of_nonneg_right hb.2 (by norm_num)⟩
  · intro φ hφ hK t
    let ψ := fun y => (deriv (deriv φ) y - deriv φ y)/2
    have hd := hφ.continuous_deriv (by simp)
    have hd₁ : ContDiff ℝ 1 (deriv φ) := (hφ.of_le (by simp) : ContDiff ℝ 2 φ).deriv'
    have hdd := hd₁.continuous_deriv (by norm_num)
    have hψ : Continuous ψ := (hdd.sub hd).div_const _
    have hK' : HasCompactSupport ψ := by
      simp only [ψ,div_eq_mul_inv]
      exact (hK.deriv.deriv.sub hK.deriv).mul_right
    obtain ⟨R,hR⟩ := hψ.bounded_above_of_compact_support hK'
    let τ' := volume.restrict (Ioc 0 t.val)
    have hτ' : τ' ≤ τ := Measure.restrict_mono (Ioc_subset_Ioc_right t.2.2) le_rfl
    let G := fun z : Ω × ℝ => ψ ((Z z.2 z.1).1)
    have hGm : Measurable G := hψ.measurable.comp hZm
    have hAV : Integrable (fun z : Ω × ℝ => A z.2 z.1) (μ.prod τ) := by
      refine (integrable_const d.amax).mono' hAm.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)] with z hz
      rw [Real.norm_of_nonneg (hA _ hz _).1]
      exact (hA _ hz _).2
    have hGI (R₀ : ℝ → Ω → ℝ) (hi : Integrable (fun z : Ω × ℝ => R₀ z.2 z.1) (μ.prod τ)) :
        Integrable (fun z : Ω × ℝ => G z * R₀ z.2 z.1) (μ.prod τ') :=
      (hi.mono_measure (Measure.prod_mono le_rfl hτ')).bdd_mul (c := R) hGm.aestronglyMeasurable
        (ae_of_all _ (fun z => hR _))
    have hTest := hJ.expected_log_price_test (hT := hT) hW (fun w => (W w).continuous) hprog
      x hxa hLog hVint φ hφ hK t
    change _ = ∫ z : Ω × ℝ,
      (A z.2 z.1/2*deriv (deriv φ) ((Z z.2 z.1).1) +
        (-A z.2 z.1/2)*deriv φ ((Z z.2 z.1).1)) ∂μ.prod τ'
    have hEqG (z : Ω × ℝ) : A z.2 z.1/2*deriv (deriv φ) ((Z z.2 z.1).1) +
        (-A z.2 z.1/2)*deriv φ ((Z z.2 z.1).1) = G z * A z.2 z.1 := by
      dsimp only [G,ψ]; ring
    simp_rw [hEqG]
    rw [hTest]
    change (∫ z, G z * V z.2 z.1 ∂μ.prod τ') = ∫ z, G z * A z.2 z.1 ∂μ.prod τ'
    rw [integral_prod_symm _ (hGI V hVint),integral_prod_symm _ (hGI A hAV)]
    apply integral_congr_ae
    filter_upwards [hPoint.filter_mono (ae_mono hτ')] with s hs
    let m := MeasurableSpace.comap (fun w => (Z s w).1) (inferInstance : MeasurableSpace ℝ)
    have hm : m ≤ mΩ := (((hxa _).mono (ℱ.le _)).measurable).comap_le
    have hG' : StronglyMeasurable[m] (fun w => G (w,s)) :=
      (hψ.measurable.comp (comap_measurable _)).stronglyMeasurable
    have hi := hs.1.bdd_mul (c := R) (hG'.mono hm).aestronglyMeasurable (ae_of_all _ (fun w => hR _))
    have hh := condExp_mul_of_stronglyMeasurable_left hG' hi hs.1
    rw [← integral_condExp (m := m) (μ := μ) hm]
    apply integral_congr_ae
    filter_upwards [hh,hs.2] with w hw hz
    calc
      _ = G (w,s) * μ[V s | m] w := hw
      _ = G (w,s) * A s w := congrArg (G (w,s) * ·) hz

end OriginalLSVCoefficientValues
end LSV
