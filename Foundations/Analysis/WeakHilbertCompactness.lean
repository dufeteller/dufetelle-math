/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Weak compactness for the two Fourier entropy fields. An ultrafilter
finer than the selected sequence retains its prescribed strong limit. -/

open Filter
open scoped Topology InnerProductSpace

namespace LSV

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every eventually norm-bounded family in a real Hilbert space has a
weak limit along the given ultrafilter. One ultrafilter can therefore be
used for both fields and every entropy test. -/
theorem hilbert_weak_limit_ultrafilter (u : ι → H) (l : Ultrafilter ι) (B : ℝ)
    (hb : ∀ᶠ n in (l : Filter ι), ‖u n‖ ≤ B) :
    ∃ U : H, ∀ h : H, Tendsto (fun n => ⟪u n,h⟫_ℝ) l (𝓝 ⟪U,h⟫_ℝ) := by
  let f : ι → WeakDual ℝ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  have hm : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) B ∈ l.map f := by
    change ∀ᶠ n in (l : Filter ι), f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall _ _
    filter_upwards [hb] with n hn
    simpa [f,Metric.mem_closedBall,dist_zero_right] using hn
  have hK := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) B
  obtain ⟨F,_,hF⟩ := hK.ultrafilter_le_nhds' (l.map f) hm
  let U := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual F)
  refine ⟨U,fun h => ?_⟩
  have he : Continuous (fun d : WeakDual ℝ H => d h) := WeakBilin.eval_continuous _ _
  have Hf : Tendsto f l (𝓝 F) := hF
  have hh := he.continuousAt.tendsto.comp Hf
  have hU : InnerProductSpace.toDual ℝ H U = WeakDual.toStrongDual F :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply _
  change Tendsto (fun n => InnerProductSpace.toDual ℝ H (u n) h) l
    (𝓝 (InnerProductSpace.toDual ℝ H U h))
  rw [hU]
  exact hh

end LSV
