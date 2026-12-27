/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! The physical pushforward of a log path has a positive pathwise lower
bound. It is random, not uniform in the law. -/
set_option autoImplicit false
namespace LSV.HestonPreparation

noncomputable section
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def physicalState : C(ℝ × ℝ, ℝ × ℝ) :=
  ⟨fun z=>(z.1,Real.exp z.2), by fun_prop⟩

def physicalPath (u : C(K, ℝ × ℝ)) : C(K, ℝ × ℝ) := physicalState.comp u

theorem physicalPath_apply (u : C(K, ℝ × ℝ)) (t : K) :
    physicalPath u t = ((u t).1,Real.exp (u t).2) := rfl

theorem physicalPath_factor_positive (u : C(K, ℝ × ℝ)) (t : K) :
    0 < (physicalPath u t).2 := Real.exp_pos _

theorem physicalPath_factor_lower (u : C(K, ℝ × ℝ)) (t : K) :
    Real.exp (-‖u‖) ≤ (physicalPath u t).2 := by
  have h : |(u t).2| ≤ ‖u‖ :=
    (show |(u t).2| ≤ ‖u t‖ by simpa only [Real.norm_eq_abs] using norm_snd_le (u t)).trans
      (u.norm_coe_le_norm t)
  change Real.exp (-‖u‖) ≤ Real.exp (u t).2
  exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (u t).2])

end
end LSV.HestonPreparation
