import LSV.StrongExistence.LocalExponentialScoreBudget
import LSV.LocalizedEnergyPrimitive

/-! Averaged exponential scores with the actual progressive energy primitive. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Along locally square-integrable paths the energy in the score is the
actual time integral of the squared progressive coefficient. -/
theorem IsContinuousLocalUnitClockItoIntegral.lintegral_exponential_progressiveEnergy_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W k : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k)
    {I : Ω → C(Icc (0 : ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le k) I)
    (hPath : ∀ w, IntegrableOn (fun s => (d.progressiveRealExtension hT.le k s w)^2) (Ioc 0 d.T))
    (t : Icc (0 : ℝ) d.T) (c : ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (c*I w t-c^2*d.progressiveEnergy hT.le k t w/2)) ∂μ) ≤ 1 := by
  let A (w : Ω) : C(Icc (0 : ℝ) d.T,ℝ) :=
    ⟨fun t => d.progressiveEnergy hT.le k t w,
      (d.progressiveEnergy_continuous_monotone hT.le k w (hPath w)).1⟩
  have hAa : StronglyAdapted ℱ (fun t w => A w t) := d.progressiveEnergy_adapted hT.le ℱ k hk
  exact hI.lintegral_exponential_score_le_one (hT := hT) hW hWc hk hAa (ae_of_all _ fun _ _ => rfl) t c

/-- If the progressive integrand is the square root of the CIR factor,
its bracket is exactly the integrated factor, including along the restarted cells. -/
theorem progressiveEnergy_of_sqrt {Ω : Type*}
    (Y : Icc (0 : ℝ) d.T → Ω → ℝ) (w : Ω) (hY : ∀ t, 0 ≤ Y t w)
    (t : Icc (0 : ℝ) d.T) :
    d.progressiveEnergy hT.le (fun r z => Real.sqrt (Y r z)) t w =
      ∫ s in Ioc 0 t.val,d.progressiveRealExtension hT.le Y s w := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  exact Real.sq_sqrt (hY (scalarTimeClamp d.T hT.le s))

end LSV.OriginalLSVCoefficientValues
