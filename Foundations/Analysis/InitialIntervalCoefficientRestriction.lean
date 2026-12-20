import Foundations.Analysis.BoundedBochnerTimePath

/-! Compatibility of continuous representatives on shorter evolution intervals. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Continuous representatives that agree on a shorter initial interval
define the same bounded time fields there. -/
theorem boundedBochnerTimePath_initialInterval_eq {X : Type*} [NormedAddCommGroup X]
    {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hτT : τ ≤ T)
    (A : C(Icc (0 : ℝ) T,X)) (B : C(Icc (0 : ℝ) τ,X))
    (hAB : ∀ (t : ℝ) (ht : t ∈ Icc 0 τ), A ⟨t,ht.1,ht.2.trans hτT⟩ = B ⟨t,ht⟩) :
    (boundedBochnerTimePath hT A : ℝ → X) =ᵐ[volume.restrict (Ioc 0 τ)] boundedBochnerTimePath hτ B := by
  have hm : volume.restrict (Ioc 0 τ) ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  filter_upwards [ae_mono hm (boundedBochnerTimePath_ae hT A),boundedBochnerTimePath_ae hτ B,
    ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc] with t ha hb ht
  have htτ : t ∈ Icc 0 τ := ⟨ht.1.le,ht.2⟩
  have htT : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.trans hτT⟩
  exact ha.trans ((congrArg A (projIcc_of_mem hT htT)).trans
    ((hAB t htτ).trans ((congrArg B (projIcc_of_mem hτ htτ)).symm.trans hb.symm)))

end DufetelleMath.Analysis
