import LSV.StrongExistence.LocalExponentialIto
import Foundations.MeasureTheory.WeightedProducts

/-! The budget of a nonnegative local stochastic exponential on each finite horizon. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Fatou along the actual exhausting stops gives integrability and the
expectation bound for a nonnegative shifted local stochastic integral. -/
theorem IsContinuousLocalUnitClockItoIntegral.integral_const_add_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {I : Ω → C(Icc (0 : ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W F I) (C : ℝ)
    (hNonneg : ∀ᵐ w ∂μ, ∀ t, 0 ≤ C+I w t) (t : Icc (0 : ℝ) d.T) :
    Integrable (fun w => C+I w t) μ ∧ (∫ w, C+I w t ∂μ) ≤ C := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⊥
  have ht : t₀ ≤ t := bot_le
  have hZero : ∀ᵐ w ∂μ, I w t₀ = 0 := hI.initial_zero
  have hm := hI.stronglyAdapted
  obtain ⟨σ,_,_,hExhaust,hStop⟩ := hI
  let Z (n : ℕ) (w : Ω) := C+I w (min t (σ n w))
  have hInt (n : ℕ) : Integrable (Z n) μ := (integrable_const C).add ((hStop.integral_martingale n).integrable t)
  have hMeas : AEStronglyMeasurable (fun w => C+I w t) μ :=
    (((hm t).mono (ℱ.le t)).const_add C).aestronglyMeasurable
  have hBudget (n : ℕ) : (∫ w, Z n w ∂μ) ≤ C := by
    have hEqual := (hStop.integral_martingale n).setIntegral_eq ht MeasurableSet.univ
    have hEq : (∫ w, I w (min t (σ n w)) ∂μ) = ∫ w, I w (min t₀ (σ n w)) ∂μ := by
      simpa only [Measure.restrict_univ] using hEqual.symm
    have hStoppedZero : ∀ᵐ w ∂μ, I w (min t₀ (σ n w)) = 0 :=
      hZero.mono fun w hw => (congrArg (I w) (min_eq_left (show t₀ ≤ σ n w from bot_le))).trans hw
    have hMeanZero : (∫ w, I w (min t₀ (σ n w)) ∂μ) = 0 :=
      (integral_congr_ae hStoppedZero).trans (integral_zero Ω ℝ)
    change (∫ w, C+I w (min t (σ n w)) ∂μ) ≤ C
    rw [integral_add (integrable_const C) ((hStop.integral_martingale n).integrable t),hEq,hMeanZero]
    simp
  have hLim : ∀ᵐ w ∂μ, Tendsto (fun n => Z n w) atTop (𝓝 (C+I w t)) := by
    filter_upwards [hExhaust] with w hw
    obtain ⟨N,hN⟩ := hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hStopT : t ≤ σ n w := by
      change t.val ≤ (σ n w).val
      rw [hN n hn]
      exact t.prop.2
    exact (congrArg (fun tt => C+I w tt) (min_eq_left hStopT)).symm
  exact nonnegative_fatou_bound Z (fun w => C+I w t) C hInt hMeas
    (fun n => hNonneg.mono fun _ hw => hw _) (hNonneg.mono fun _ hw => hw t) hBudget hLim

/-- The exponential of the normalized log stochastic integral has the
unit expectation budget needed for Gaussian mixtures. -/
theorem IsContinuousLocalUnitClockItoIntegral.lintegral_exponential_price_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W k : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k)
    {M : Ω → C(Icc (0 : ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le k) M)
    (X : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (hE : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      X w t = X w ⟨0,le_rfl,hT.le⟩ + M w t -
        d.bracketDensityPrimitive (fun s z => (d.progressiveRealExtension hT.le k s z)^2) t w / 2)
    (hInit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ = 0)
    (t : Icc (0 : ℝ) d.T) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (X w t)) ∂μ) ≤ 1 := by
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let S (w : Ω) : C(Icc (0 : ℝ) d.T,ℝ) :=
    ⟨fun t => Real.exp (X w t)-Real.exp (X w t₀),
      (Real.continuous_exp.comp (X w).continuous).sub continuous_const⟩
  have hS := hI.exponential_price (hT := hT) hW hWc hk X hXa hE
  have he : ∀ᵐ w ∂μ, ∀ r, 1+S w r = Real.exp (X w r) := by
    filter_upwards [hInit] with w hw r
    change 1+(Real.exp (X w r)-Real.exp (X w t₀)) = Real.exp (X w r)
    rw [hw,Real.exp_zero]
    ring
  have hNonneg : ∀ᵐ w ∂μ, ∀ r, 0 ≤ 1+S w r :=
    he.mono fun _ hw r => (Real.exp_nonneg _).trans_eq (hw r).symm
  obtain ⟨hIntegrable,hBound⟩ := hS.integral_const_add_le (hT := hT) 1 hNonneg t
  have hRep : (fun w => 1+S w t) =ᵐ[μ] fun w => Real.exp (X w t) := he.mono fun _ hw => hw t
  have hIExp : Integrable (fun w => Real.exp (X w t)) μ := hIntegrable.congr hRep
  rw [← ofReal_integral_eq_lintegral_ofReal hIExp (ae_of_all _ fun _ => Real.exp_nonneg _),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((integral_congr_ae hRep).symm.le.trans hBound)

end LSV.OriginalLSVCoefficientValues
