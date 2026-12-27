/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.LocalExponentialIto
import LSV.StrongExistence.FactorFirstPriceBrownian
import LSV.StrongExistence.FactorFirstPrice
import LSV.StrongExistence.JointLogPriceTransport
import LSV.StrongExistence.Proposition154
import LSV.PositiveFactor.Scaffold.OriginalIntegrandCongruence

/-! The logarithmic and exponential price descriptions of a fixed calibrated law. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- The factor multiplying the correlated price noise. On the weak
solution's domain this is the square root of the calibrated variance. -/
noncomputable def calibratedLogPriceVolatility (a M : ℝ × ℝ → ℝ)
    (v : ℝ × (ℝ × ℝ) → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt (a (z.1,z.2.1))*Real.sqrt (v z)*(Real.sqrt (M (z.1,z.2.1)))⁻¹

noncomputable def calibratedLogPriceDrift (a M : ℝ × ℝ → ℝ)
    (v : ℝ × (ℝ × ℝ) → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  -(calibratedLogPriceVolatility a M v z)^2/2

theorem calibratedLogPriceVolatility_formula
    (a M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ) (z : ℝ × (ℝ × ℝ))
    (ha : 0 ≤ a (z.1,z.2.1)) (hv : 0 ≤ v z) :
    calibratedLogPriceVolatility a M v z = Real.sqrt (a (z.1,z.2.1)*v z/M (z.1,z.2.1)) := by
  rw [Real.sqrt_div (mul_nonneg ha hv),Real.sqrt_mul ha]
  rfl

theorem calibratedLogPriceDrift_formula
    (a M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ) (z : ℝ × (ℝ × ℝ))
    (ha : 0 ≤ a (z.1,z.2.1)) (hM : 0 ≤ M (z.1,z.2.1)) (hv : 0 ≤ v z) :
    calibratedLogPriceDrift a M v z = -(a (z.1,z.2.1)*v z/M (z.1,z.2.1))/2 := by
  rw [calibratedLogPriceDrift, calibratedLogPriceVolatility_formula a M v z ha hv,
    Real.sq_sqrt (div_nonneg (mul_nonneg ha hv) hM)]

theorem calibratedLogPriceVolatility_measurable
    (a M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hv : Measurable v) :
    Measurable (calibratedLogPriceVolatility a M v) := by
  unfold calibratedLogPriceVolatility
  fun_prop

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

theorem log_price_primitive_eq_clock
    {Ω : Type*} (X : Ω → VectorPath d.T) (g : ℝ × (ℝ × ℝ) → ℝ)
    (t : Icc (0 : ℝ) d.T) (w : Ω) :
    planarPathCoefficientIntegral (fun z => -(g z)^2/2) d.T hT.le t.val (X w) =
      -(d.bracketDensityPrimitive
        (fun s z => (d.progressiveRealExtension hT.le (fun t w => g (t.val,X w t)) s z)^2) t w)/2 := by
  unfold planarPathCoefficientIntegral bracketDensityPrimitive
  rw [← integral_neg,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  rw [progressiveRealExtension,scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2.trans t.2.2⟩]

/-- Recover the exponential-price certificates from a log-price driven
by its two orthogonal factor-first noises. -/
theorem HasFactorFirstLogPriceEquation.exponential_price
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (X : Ω → VectorPath d.T) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hBU : Martingale (fun t w => B t w*U t w) ℱ μ)
    (k ρ : ℝ × (ℝ × ℝ) → ℝ) (hk : Measurable k) (hρ : Measurable ρ)
    (hGap : ∀ t w, |ρ (t.val,X w t)| ≤ 1)
    (hLog : d.HasFactorFirstLogPriceEquation hT.le (fun z => -(k z)^2/2) (fun z => k z*ρ z)
      (fun z => k z*Real.sqrt (1-(ρ z)^2)) μ ℱ X B U) :
    ∃ J K : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
        (d.progressiveRealExtension hT.le (fun t w => (Real.exp (X w t).1*k (t.val,X w t))*ρ (t.val,X w t))) J ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U
        (d.progressiveRealExtension hT.le (fun t w => (Real.exp (X w t).1*k (t.val,X w t))*
          Real.sqrt (1-(ρ (t.val,X w t))^2))) K ∧
      ∀ᵐ w ∂μ, ∀ t, Real.exp (X w t).1 =
        Real.exp (X w ⟨0,le_rfl,hT.le⟩).1 + J w t + K w t := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let r (t : Icc (0 : ℝ) d.T) (w : Ω) := ρ (t.val,X w t)
  let g (t : Icc (0 : ℝ) d.T) (w : Ω) := k (t.val,X w t)
  let x (w : Ω) : C(Icc (0 : ℝ) d.T,ℝ) := ContinuousMap.fst.comp (X w)
  let u := fun t w => Real.exp (X w t).1*g t w
  have hr := adapted_path_coefficient_progressive ℱ X hXa ρ hρ
  have hg := adapted_path_coefficient_progressive ℱ X hXa k hk
  have hx : StronglyAdapted ℱ (fun t w => x w t) := fun t => (hXa t).fst
  have hu : IsStronglyProgressive ℱ u :=
    fun t => (Real.continuous_exp.comp_stronglyMeasurable
      ((hx.isStronglyProgressive_of_continuous (fun w => (x w).continuous)) t)).mul (hg t)
  obtain ⟨J,K,hJ,hK,_,hE⟩ := hLog
  have henergy : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => (d.progressiveRealExtension hT.le g s w)^2) (Ioc 0 d.T) := by
    filter_upwards [hJ.pathwise_energy (hT := hT),hK.pathwise_energy (hT := hT)] with w h₁ h₂
    apply (h₁.add h₂).congr
    apply ae_of_all
    intro s
    let t := scalarTimeClamp d.T hT.le s
    have hh : (r t w)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hGap t w) 2
    have hs : (Real.sqrt (1-(r t w)^2))^2 = 1-(r t w)^2 := Real.sq_sqrt (sub_nonneg.mpr hh)
    change (g t w*r t w)^2+(g t w*Real.sqrt (1-(r t w)^2))^2 = (g t w)^2
    rw [mul_pow,mul_pow,hs]
    ring
  obtain ⟨A,hA,hAB,hAU⟩ := exists_price_brownian_of_factor_first (hT := hT) μ ℱ hcomplete
    B U r hB hU hBc hUc hBU hr hGap
  obtain ⟨M,hM⟩ := d.brownian_exists_continuous_local_unitClockIntegral_of_ae (hT := hT)
    μ ℱ (fun t w => A w t) g hA (fun w => (A w).continuous) hg henergy
  rw [hcomplete] at hM
  obtain ⟨J',K',hJ',hK',he⟩ := d.exists_factor_first_price_integrals
    hT μ ℱ hcomplete (fun t w => A w t) B U g r hA hB hU
    (fun w => (A w).continuous) hBc hUc hg hr hGap hAB hAU hBU M hM
  have hu₀ : IsStronglyProgressive ℱ (fun t w => g t w*r t w) := fun t => (hg t).mul (hr t)
  have hv₀ : IsStronglyProgressive ℱ (fun t w => g t w*Real.sqrt (1-(r t w)^2)) := fun t =>
    (hg t).mul (Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.sub ((hr t).pow 2)))
  have hj := hJ'.unique (hT := hT) hJ hB.martingale hB.square_martingale hB.memLp_two hBc hu₀
  have hk' := hK'.unique (hT := hT) hK hU.martingale hU.square_martingale hU.memLp_two hUc hv₀
  have hLogA : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      x w t = x w ⟨0,le_rfl,hT.le⟩ + M w t -
        d.bracketDensityPrimitive
          (fun s z => (d.progressiveRealExtension hT.le g s z)^2) t w/2 := by
    filter_upwards [he,hj,hk',hE] with w he hj hKw hh t
    have hm : M w t = J w t+K w t := by rw [he t,hj t,hKw t]
    have hh := hh t
    rw [log_price_primitive_eq_clock (hT := hT) X k t w] at hh
    change (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + M w t - _/2
    rw [hh,hm]
    ring
  let S (w : Ω) : C(Icc (0 : ℝ) d.T,ℝ) :=
    ⟨fun t => Real.exp (x w t)-Real.exp (x w ⟨0,le_rfl,hT.le⟩),
      (Real.continuous_exp.comp (x w).continuous).sub continuous_const⟩
  have hS := hM.exponential_price (hT := hT) hA (fun w => (A w).continuous) hg x hx hLogA
  rw [hcomplete] at hS
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := d.exists_factor_first_price_integrals
    hT μ ℱ hcomplete (fun t w => A w t) B U u r hA hB hU
    (fun w => (A w).continuous) hBc hUc hu hr hGap hAB hAU hBU S hS
  refine ⟨P,Q,hP,hQ,?_⟩
  filter_upwards [hPQ] with w hw t
  have he := hw t
  change Real.exp (X w t).1 - Real.exp (X w ⟨0,le_rfl,hT.le⟩).1 = _ at he
  linarith

/-- Both genuine equations in the factor-first logarithmic representation
(15.6), including absolute time integrability of the two drift terms. -/
def HasCalibratedFactorFirstLogEquations (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (B U : Icc (0 : ℝ) d.T → Ω → ℝ) : Prop :=
  d.HasFactorFirstLogPriceEquation hT (calibratedLogPriceDrift d.a M v)
    (fun z => calibratedLogPriceVolatility d.a M v z*ρ z)
    (fun z => calibratedLogPriceVolatility d.a M v z*Real.sqrt (1-(ρ z)^2)) μ ℱ X B U ∧
  d.HasIntegrableFactorDrift hT b μ X ∧
  ∃ L : Ω → C(Icc (0 : ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
      (d.progressiveRealExtension hT (fun t w => σ (t.val,(X w t).2))) L ∧
    ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T, (X w t).2 = (X w ⟨0,le_rfl,hT⟩).2 +
      planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT t.val (X w) + L w t

theorem HasCalibratedFactorFirstLogEquations.relativeCompleted
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {X : Ω → VectorPath d.T} (hXa : StronglyAdapted ℱ (fun t w => X w t))
    {B U : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    {M b σ : ℝ × ℝ → ℝ} {v ρ : ℝ × (ℝ × ℝ) → ℝ}
    (hM : Measurable M) (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (hLog : d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ μ ℱ X B U) :
    d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ μ (relativeCompletedFiltration μ ℱ) X B U := by
  let k := calibratedLogPriceVolatility d.a M v
  have hk := calibratedLogPriceVolatility_measurable d.a M v d.a_measurable hM hv
  obtain ⟨⟨J,K,hJ,hK,hDrift,hEq⟩,hD,L,hL,hYL⟩ := hLog
  have hp := adapted_path_coefficient_progressive ℱ X hXa (fun z => k z*ρ z) (hk.mul hρ)
  have hq := adapted_path_coefficient_progressive ℱ X hXa (fun z => k z*Real.sqrt (1-(ρ z)^2))
    (hk.mul ((measurable_const.sub (hρ.pow_const 2)).sqrt))
  have hl := adapted_path_coefficient_progressive ℱ X hXa (fun z => σ (z.1,z.2.2))
    (hσ.comp (measurable_fst.prodMk measurable_snd.snd))
  exact ⟨⟨J,K,hJ.relativeCompleted (hT := hT) hB hBc hp,hK.relativeCompleted (hT := hT) hU hUc hq,
    hDrift,hEq⟩,hD,L,hL.relativeCompleted (hT := hT) hB hBc hl,hYL⟩

/-- Values of the correlation away from the support of the given weak
solution do not enter either Itô integral. -/
theorem HasCalibratedFactorFirstLogEquations.congr_correlation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    {X : Ω → VectorPath d.T} (hXa : StronglyAdapted ℱ (fun t w => X w t))
    {B U : Icc (0 : ℝ) d.T → Ω → ℝ}
    {M b σ : ℝ × ℝ → ℝ} {v ρ ρ' : ℝ × (ℝ × ℝ) → ℝ}
    (hM : Measurable M) (hv : Measurable v) (hρ' : Measurable ρ')
    (he : ∀ᵐ w ∂μ, ∀ t, ρ (t.val,X w t) = ρ' (t.val,X w t))
    (hLog : d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ μ ℱ X B U) :
    d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ' μ ℱ X B U := by
  let k := calibratedLogPriceVolatility d.a M v
  have hk := calibratedLogPriceVolatility_measurable d.a M v d.a_measurable hM hv
  obtain ⟨⟨J,K,hJ,hK,hDrift,hEq⟩,hD,hL⟩ := hLog
  have hp := adapted_path_coefficient_progressive ℱ X hXa (fun z => k z*ρ' z) (hk.mul hρ')
  have hq := adapted_path_coefficient_progressive ℱ X hXa (fun z => k z*Real.sqrt (1-(ρ' z)^2))
    (hk.mul ((measurable_const.sub (hρ'.pow_const 2)).sqrt))
  have hJ' := hJ.congr_integrand_path_ae hcomplete
    (d.progressiveRealExtension_measurable hT.le ℱ _ hp)
    (he.mono (fun w hw => ae_of_all _ (fun s => by
      simp only [k,progressiveRealExtension,hw (scalarTimeClamp d.T hT.le s)])))
  have hK' := hK.congr_integrand_path_ae hcomplete
    (d.progressiveRealExtension_measurable hT.le ℱ _ hq)
    (he.mono (fun w hw => ae_of_all _ (fun s => by
      simp only [k,progressiveRealExtension,hw (scalarTimeClamp d.T hT.le s)])))
  exact ⟨⟨J,K,hJ',hK',hDrift,hEq⟩,hD,hL⟩

theorem HasCalibratedFactorFirstLogEquations.exponential
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (X : Ω → VectorPath d.T) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hBU : Martingale (fun t w => B t w*U t w) ℱ μ)
    (M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (hGap : ∀ t w, |ρ (t.val,X w t)| ≤ 1)
    (hLog : d.HasCalibratedFactorFirstLogEquations hT.le M b σ v ρ μ ℱ X B U) :
    d.HasSpecifiedFactorFirstEquations hT.le
      (FactorFirstCoefficients.ofCalibrated d.a M b σ v ρ d.a_measurable hM hb hσ hv hρ) μ ℱ X B U := by
  let c := FactorFirstCoefficients.ofCalibrated d.a M b σ v ρ d.a_measurable hM hb hσ hv hρ
  let k := calibratedLogPriceVolatility d.a M v
  obtain ⟨J,K,hJ,hK,hE⟩ := hLog.1.exponential_price (hT := hT) hcomplete X hXa B U hB hU hBc hUc
    hBU k ρ (calibratedLogPriceVolatility_measurable d.a M v d.a_measurable hM hv) hρ hGap
  obtain ⟨L,hL,hEY⟩ := hLog.2.2
  have heB (z : ℝ × (ℝ × ℝ)) : c.priceB z = (Real.exp z.2.1*k z)*ρ z := by
    simp only [c,FactorFirstCoefficients.ofCalibrated,factorFirstPricePrefactor,
      factorFirstCorrelation,Prod.smul_fst,smul_eq_mul,k,calibratedLogPriceVolatility]
    ring
  have heU (z : ℝ × (ℝ × ℝ)) : c.priceU z =
      (Real.exp z.2.1*k z)*Real.sqrt (1-(ρ z)^2) := by
    simp only [c,FactorFirstCoefficients.ofCalibrated,factorFirstPricePrefactor,
      factorFirstCorrelation,Prod.smul_snd,smul_eq_mul,k,calibratedLogPriceVolatility]
    ring
  change d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X B U
  exact ⟨J,K,L,(by simpa only [heB] using hJ),(by simpa only [heU] using hK),hL,
    (hE.and hEY).mono (fun _ hw t => ⟨hw.1 t,hw.2 t⟩)⟩

end OriginalLSVCoefficientValues
end LSV
