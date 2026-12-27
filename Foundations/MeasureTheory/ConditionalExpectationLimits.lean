/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Limits of conditional expectations

For a fixed integrable variable, a measurable L¹ limit of conditional
expectations identifies its conditional expectation on a common
sub-sigma-algebra.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace LSV

/-- Suppose the conditioning sigma-algebras eventually contain `m`. An
`m`-measurable L¹ limit of these conditional expectations agrees almost
surely with the conditional expectation on `m`. -/
theorem ae_eq_condExp_of_tendsto_L1_condExp {Ω E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : MeasurableSpace Ω) (mSeq : ι → MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ m₀) (hmSeq : ∀ i, mSeq i ≤ m₀)
    {l : Filter ι} [l.NeBot] (hbelow : ∀ᶠ i in l, m ≤ mSeq i)
    {f g : Ω → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hgm : AEStronglyMeasurable[m] g μ)
    (hconv : Tendsto (fun i => eLpNorm (μ[f | mSeq i] - g) 1 μ) l (𝓝 0)) :
    g =ᵐ[μ] μ[f | m] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ => hg.integrableOn) _ hgm
  intro A hA _
  have hlim := tendsto_setIntegral_of_L1' g
    (Eventually.of_forall (fun i => integrable_condExp (m := mSeq i))) hconv A
  have he : (fun i => ∫ ω in A, μ[f | mSeq i] ω ∂μ) =ᶠ[l]
      (fun _ => ∫ ω in A, f ω ∂μ) :=
    hbelow.mono (fun i hi => setIntegral_condExp (hmSeq i) hf (hi A hA))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

end LSV
