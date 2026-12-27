/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityBias
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# From polarised covariance to independence of the two draws
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}


open ProbabilityTheory
variable {Y : Measure α} [IsProbabilityMeasure Y] {κ σ : Kernel α ℝ}
  [IsMarkovKernel κ] [IsMarkovKernel σ] {m : α → ℝ}


/-- Measure form of (42). The first coordinate of the first summand is
sampled from the biased law. -/
def Covariance (Y : Measure α) (κ σ : Kernel α ℝ) :=
  Y.bind (σ.prod κ) + Y.bind (κ.prod σ) =
    (Y.bind σ).prod (Y.bind κ) + (Y.bind κ).prod (Y.bind σ)

omit [IsProbabilityMeasure Y] in
theorem projections (Y : Measure α) (κ σ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel σ] :
    (Y.bind (σ.prod κ)).fst = Y.bind σ ∧ (Y.bind (σ.prod κ)).snd = Y.bind κ ∧
    (Y.bind (σ.prod κ)).map Prod.swap = Y.bind (κ.prod σ) := by
  refine ⟨?_,?_,?_⟩
  · ext E hE
    rw [Measure.fst,Measure.map_apply measurable_fst hE,
      Measure.bind_apply (measurable_fst hE) (σ.prod κ).measurable.aemeasurable,
      Measure.bind_apply hE σ.measurable.aemeasurable]
    apply lintegral_congr
    intro z
    rw [Kernel.prod_apply,← Measure.map_apply measurable_fst hE,Measure.map_fst_prod,
      measure_univ,one_smul]
  · ext E hE
    rw [Measure.snd,Measure.map_apply measurable_snd hE,
      Measure.bind_apply (measurable_snd hE) (σ.prod κ).measurable.aemeasurable,
      Measure.bind_apply hE κ.measurable.aemeasurable]
    apply lintegral_congr
    intro z
    rw [Kernel.prod_apply,← Measure.map_apply measurable_snd hE,Measure.map_snd_prod,
      measure_univ,one_smul]
  ext E hE
  rw [Measure.map_apply measurable_swap hE,
    Measure.bind_apply (measurable_swap hE) (σ.prod κ).measurable.aemeasurable,
    Measure.bind_apply hE (κ.prod σ).measurable.aemeasurable]
  apply lintegral_congr
  intro z
  rw [Kernel.prod_apply,Kernel.prod_apply,← Measure.map_apply measurable_swap hE,Measure.prod_swap]

omit [IsProbabilityMeasure Y] in
theorem Covariance.coupled (hv : Covariance Y κ σ) (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z)) :
    Coupled (Y.bind κ) (Y.bind σ) (Y.bind (σ.prod κ)) := by
  obtain ⟨hf,hs,hw⟩ := projections Y κ σ
  refine ⟨(Measure.ae_comp_iff (by measurability)).mpr (h.mono fun _ hz => hz.lives),
    (Measure.ae_comp_iff (by measurability)).mpr (h.mono fun _ hz => hz.biased),hf,hs,
    by rw [hw]; exact hv,?_⟩
  rw [hw,tilt,withDensity_add_measure]
  exact (mixture_orientation h).symm

theorem Covariance.independent (hv : Covariance Y κ σ) (h : ∀ᵐ z ∂Y, Bias (κ z) (σ z) (m z))
    (hi : Integrable id (Y.bind κ)) :
    Y.bind (σ.prod κ) = (Y.bind σ).prod (Y.bind κ) :=
  (hv.coupled h).independent hi


end Rigidity

end
end LSV.Calibration.CIR
