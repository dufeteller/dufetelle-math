/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.Probability.FiniteHorizonBrownian
import DufetelleMath.StochasticCalculus.GaussianMartingaleCharacteristic
import DufetelleMath.Probability.GaussianCharacteristic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A finite-horizon version of Lévy's characterization with an explicit
fourth-moment budget. The proof derives the Gaussian increments and their
independence from characteristic functions, rather than importing them. -/
theorem finiteHorizonBrownian_of_unit_bracket_fourth {Ω : Type*}
    [MeasurableSpace Ω] (T : ℝ) (hT : 0≤T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ,Continuous (fun t => M t ω))
    (hzero : M ⟨0,⟨le_rfl,hT⟩⟩=ᵐ[μ] (fun _ => 0))
    (hQ : Martingale (fun t ω => (M t ω)^2-t.1) ℱ μ)
    (hM2 : ∀ t,MemLp (M t) 2 μ)
    (K : ℝ) (hK : 0≤K)
    (hfour : ∀ s t : Icc (0:ℝ) T, s≤t →
      Integrable (fun ω => (M t ω-M s ω)^4) μ ∧
      (∫ ω,(M t ω-M s ω)^4 ∂μ)≤K*(t.1-s.1)^2) :
    FiniteHorizonBrownian T hT μ ℱ M := by
  have hi (s t : Icc (0:ℝ) T) (hst : s≤t) :=
    gaussian_independent_of_tested_characteristic (ℱ s) μ (ℱ.le s)
      (fun ω => M t ω-M s ω)
      (((hM.stronglyMeasurable t).mono (ℱ.le t)).measurable.sub
        ((hM.stronglyMeasurable s).mono (ℱ.le s)).measurable)
      ⟨t.1-s.1,sub_nonneg.mpr hst⟩
      (martingale_unit_bracket_gaussian_characteristic T μ ℱ M hM hQ hM2 K hK hfour s t hst)
  exact ⟨hM.stronglyAdapted,hcont,hzero,fun s t hst => (hi s t hst).1,
    fun s t hst => (hi s t hst).2⟩

end
end LSV
