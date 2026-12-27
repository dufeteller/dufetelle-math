/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotContinuity

/-! Passing time-continuous trace identities from almost everywhere to every time. -/

open Filter MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Two continuous traces on a positive initial interval agree everywhere
if their clamped representatives agree almost everywhere. -/
theorem continuousMap_eq_of_ae_initialTrace {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : ℝ} (hT : 0 < T) {f g : C(Icc (0 : ℝ) T,X)}
    (he : (fun t => f (projIcc 0 T hT.le t)) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun t => g (projIcc 0 T hT.le t))) : f = g := by
  let F (t : ℝ) := f (projIcc 0 T hT.le t)
  let G (t : ℝ) := g (projIcc 0 T hT.le t)
  have hf : Continuous F := f.continuous.comp continuous_projIcc
  have hg : Continuous G := g.continuous.comp continuous_projIcc
  have h : F =ᵐ[volume.restrict (Ioo 0 T)] G :=
    ae_mono (Measure.restrict_mono_set _ Ioo_subset_Ioc_self) he
  have hEq := (Measure.eqOn_Ioo_of_ae_eq volume h hf.continuousOn hg.continuousOn).closure hf hg
  rw [closure_Ioo hT.ne] at hEq
  ext t
  have ht := hEq t.prop
  change F t.val = G t.val at ht
  exact ((congrArg f (projIcc_of_mem hT.le t.prop)).symm.trans ht).trans
    (congrArg g (projIcc_of_mem hT.le t.prop))

end DufetelleMath.Analysis
