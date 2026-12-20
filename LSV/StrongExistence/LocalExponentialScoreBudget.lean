import LSV.StrongExistence.LocalExponentialExpectation
import LSV.VariableBracketItoScaling

/-! The self-normalized exponential budget of a continuous local Itô integral. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The normalized exponential has expectation at most one for every real
coefficient when the continuous energy path equals the actual bracket primitive. -/
theorem IsContinuousLocalUnitClockItoIntegral.lintegral_exponential_score_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W k : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k)
    {I : Ω → C(Icc (0 : ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le k) I)
    {A : Ω → C(Icc (0 : ℝ) d.T,ℝ)} (hAa : StronglyAdapted ℱ (fun t w => A w t))
    (hA : ∀ᵐ w ∂μ, ∀ t, A w t =
      d.bracketDensityPrimitive (fun s z => (d.progressiveRealExtension hT.le k s z)^2) t w)
    (t : Icc (0 : ℝ) d.T) (c : ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (c*I w t-c^2*A w t/2)) ∂μ) ≤ 1 := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⊥
  let X (w : Ω) : C(Icc (0 : ℝ) d.T,ℝ) := c • I w - (c^2/2) • A w
  have hX (w : Ω) (r : Icc (0 : ℝ) d.T) : X w r = c*I w r-c^2*A w r/2 := by
    simp only [X,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  have hXa : StronglyAdapted ℱ (fun r w => X w r) := by
    intro r
    simp only [X,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact (stronglyMeasurable_const.mul (hI.stronglyAdapted r)).sub
      (stronglyMeasurable_const.mul (hAa r))
  have hX₀ : ∀ᵐ w ∂μ, X w t₀ = 0 := by
    filter_upwards [hI.initial_zero,hA] with w hw ha
    rw [hX,show I w t₀ = 0 from hw,ha t₀]
    change c*0-c^2*(∫ s in Ioc 0 (0 : ℝ), (d.progressiveRealExtension hT.le k s w)^2)/2 = 0
    simp
  let e (r : Icc (0 : ℝ) d.T) (w : Ω) := c*k r w
  have he : IsStronglyProgressive ℱ e := fun r => stronglyMeasurable_const.mul (hk r)
  have hScaled : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le e) (fun w => c • I w) := hI.const_mul c
  have hEq : ∀ᵐ w ∂μ, ∀ r : Icc (0 : ℝ) d.T,
      X w r = X w ⟨0,le_rfl,hT.le⟩+(c • I w) r-
        d.bracketDensityPrimitive (fun s z => (d.progressiveRealExtension hT.le e s z)^2) r w/2 := by
    filter_upwards [hX₀,hA] with w hx ha r
    have heq : d.bracketDensityPrimitive (fun s z => (d.progressiveRealExtension hT.le e s z)^2) r w = c^2*A w r := by
      rw [ha r]
      simp only [bracketDensityPrimitive,progressiveRealExtension,e,mul_pow,integral_const_mul]
    rw [show (⟨0,le_rfl,hT.le⟩ : Icc (0 : ℝ) d.T) = t₀ from rfl,hx,heq,hX,
      ContinuousMap.smul_apply,smul_eq_mul,zero_add]
  simpa only [hX] using hScaled.lintegral_exponential_price_le_one (hT := hT) hW hWc he X hXa hEq hX₀ t

end LSV.OriginalLSVCoefficientValues
