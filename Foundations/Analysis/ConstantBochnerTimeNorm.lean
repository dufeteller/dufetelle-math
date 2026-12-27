/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact short-time Bochner norm of a constant field. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A time-independent forcing field has square-integrable norm equal
to its spatial norm times the square root of the time horizon. -/
theorem norm_toLp_constant_on_initialInterval {X : Type*} [NormedAddCommGroup X] (T : ℝ)
    (hT : 0 ≤ T) (x : X) :
    let μ := volume.restrict (Ioc 0 T)
    ‖(memLp_const (μ := μ) (p := 2) x).toLp (fun _ => x)‖ = Real.sqrt T*‖x‖ := by
  intro μ
  have hμ : μ.real univ = T := by
    change (volume.restrict (Ioc 0 T) univ).toReal = T
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT]
  rw [Lp.norm_def,eLpNorm_congr_ae (MemLp.coeFn_toLp _),toReal_eLpNorm,
    lpNorm_const' (by norm_num) (by simp),hμ,ENNReal.toReal_ofNat,Real.sqrt_eq_rpow]
  rw [show (2 : ℝ)⁻¹ = 1/2 by norm_num,mul_comm]

end DufetelleMath.Analysis
