/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ContinuousMartingaleLipschitzClockFourth
import LSV.FiniteHorizonBrownian

/-!
# Lévy's characterization on a finite horizon

The unit-clock martingale identities give square-integrable time slices
and fourth-increment bounds. These feed the tested characteristic-function
argument, which gives Gaussian increments independent of the past filtration.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The fourth-moment budget is derived from the continuous unit-clock
martingale identities. The deterministic unit clock is a special case of the bounded-speed estimate.
Neither a fourth moment nor a Gaussian increment law is assumed. -/
theorem continuous_unit_clock_fourth_moments
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀ω,Continuous (M · ω)) (h0:M ⊥=ᵐ[μ]0)
    (hQ:Martingale (fun t ω=>(M t ω)^2-t.1) ℱ μ) :
    (∀t,MemLp (M t) 2 μ) ∧
    ∀s t:Icc (0:ℝ) d.T,s≤t→Integrable (fun ω=>(M t ω-M s ω)^4) μ ∧
      (∫ω,(M t ω-M s ω)^4 ∂μ)≤8*(t.1-s.1)^2 := by
  refine ⟨fun u => ?_, fun s t hst => ?_⟩
  · apply (memLp_two_iff_integrable_sq (hM.integrable u).aestronglyMeasurable).2
    have he : (fun ω => M u ω ^ 2) =
        (fun ω => M u ω ^ 2 - u.1) + (fun _ => u.1) := by
      funext ω
      exact (sub_add_cancel _ _).symm
    rw [he]
    exact (hQ.integrable u).add (integrable_const u.1)
  · exact d.continuous_lipschitz_clock_fourth_bound_ae_zero hT μ ℱ M
      (fun u _ => u.1) hM hQ hc (fun _ => continuous_subtype_val) h0
      (fun _ _ _ _ => le_rfl) s t hst

/-- Lévy's characterization for the continuous unit-clock martingales
constructed here. Gaussianity and independence from the whole past are
conclusions; the auxiliary fourth-moment estimate is proved above. -/
theorem finiteHorizonBrownian_of_continuous_unit_clock
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀ω,Continuous (M · ω)) (h0:M ⊥=ᵐ[μ]0)
    (hQ:Martingale (fun t ω=>(M t ω)^2-t.1) ℱ μ) :
    FiniteHorizonBrownian d.T hT.le μ ℱ M := by
  obtain ⟨hM2,h4⟩:=d.continuous_unit_clock_fourth_moments hT μ ℱ M hM hc h0 hQ
  exact finiteHorizonBrownian_of_unit_bracket_fourth d.T hT.le μ ℱ M hM
    (ae_of_all _ hc) h0 hQ hM2 8 (by norm_num) h4

end OriginalLSVCoefficientValues
end
end LSV
