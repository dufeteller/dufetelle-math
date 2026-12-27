/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.LocalProperty

/-!
# Initial shifts of local martingales

Adding an integrable initial random variable preserves local martingality.
The original localizing sequence can be used, including at zero stopping times.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Adding an integrable initial random variable preserves local
martingales. The indicator at a zero localizing time is retained, so no
assumption that the new process starts at zero is needed. -/
theorem local_martingale_add_initial_banach
    {Ω ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω] [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    [SigmaFiniteFiltration μ ℱ] (X : ι → Ω → E)
    (hX : ProbabilityTheory.Locally (fun Y => Martingale Y ℱ μ) ℱ X μ)
    (H : Ω → E) (hH : StronglyMeasurable[ℱ ⊥] H) (hi : Integrable H μ) :
    ProbabilityTheory.Locally (fun Y => Martingale Y ℱ μ) ℱ
      (fun t u => X t u + H u) μ := by
  classical
  let τ := hX.localSeq
  refine ⟨τ, hX.isLocalizingSequence_localSeq, ?_⟩
  intro n
  let E : Set Ω := {u | ((⊥ : ι) : WithTop ι) < τ n u}
  have hE : MeasurableSet[ℱ ⊥] E := by
    simpa only [E, Set.compl_ofPred, not_le] using
      (hX.isLocalizingSequence_localSeq.isStoppingTime n ⊥).compl
  have hC : Martingale (fun _ : ι => E.indicator H) ℱ μ :=
    martingale_const_fun ℱ μ (hH.indicator hE) (hi.indicator (ℱ.le ⊥ _ hE))
  convert (hX.stoppedProcess_localSeq n).add hC using 1
  funext t u
  change E.indicator (fun u => X ((min (↑t) (τ n u)).untopA) u + H u) u =
    E.indicator (X ((min (↑t) (τ n u)).untopA)) u + E.indicator H u
  by_cases hu : u ∈ E
  · simp only [Set.indicator_of_mem hu]
  · simp only [Set.indicator_of_notMem hu, zero_add]

/-- A time-constant integrable shift measurable at the initial time leaves
local martingality equivalent to that of the original process. -/
theorem local_martingale_add_initial_iff
    {Ω ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    [SigmaFiniteFiltration μ ℱ] (X : ι → Ω → E) (H : Ω → E)
    (hH : StronglyMeasurable[ℱ ⊥] H) (hi : Integrable H μ) :
    Locally (fun Y => Martingale Y ℱ μ) ℱ (fun t ω => X t ω + H ω) μ ↔
      Locally (fun Y => Martingale Y ℱ μ) ℱ X μ := by
  refine ⟨?_, fun hX => local_martingale_add_initial_banach μ ℱ X hX H hH hi⟩
  intro hX
  simpa only [Pi.neg_apply, add_neg_cancel_right] using
    local_martingale_add_initial_banach μ ℱ _ hX (-H) hH.neg hi.neg

end
end LSV
