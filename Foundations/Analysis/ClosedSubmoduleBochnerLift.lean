/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L2Space

/-! Lift a square-integrable field into a closed submodule. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- An almost-everywhere constrained Bochner field is represented in the
submodule with exactly the same square-integrable norm. -/
theorem exists_closedSubmoduleBochnerLift {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Submodule ℝ E)
    (f : Lp E 2 μ) (hf : ∀ᵐ t ∂μ, f t ∈ S) :
    ∃ g : Lp (S : Type _) 2 μ, ‖g‖ = ‖f‖ ∧ (fun t => (g t).val) =ᵐ[μ] f := by
  classical
  let g (t : α) : S := if ht : f t ∈ S then ⟨f t,ht⟩ else 0
  have hVal : (fun t => (g t).val) =ᵐ[μ] f := hf.mono fun t ht => by simp [g,ht]
  have hgMeas : AEStronglyMeasurable g μ :=
    (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff (g := Subtype.val)).mp
      ((Lp.aestronglyMeasurable f).congr hVal.symm)
  have hNorm : eLpNorm g 2 μ = eLpNorm f 2 μ :=
    eLpNorm_congr_norm_ae hgMeas (Lp.aestronglyMeasurable f)
      (hVal.mono fun _ ht => congrArg norm ht)
  have hLp : MemLp g 2 μ := memLp_iff.mpr (hNorm.trans_lt (memLp_iff.mp (Lp.memLp f)))
  refine ⟨hLp.toLp g,?_,((hLp.coeFn_toLp).fun_comp Subtype.val).trans hVal⟩
  rw [Lp.norm_toLp,Lp.norm_def,hNorm]

end DufetelleMath.Analysis
