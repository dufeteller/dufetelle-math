/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorBalance

/-! Shift the reference density ratio and its derivative to a pricing interval. -/

open Set
open scoped ContDiff
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T s t : ℝ} {f d : ℝ → ℝ → ℝ}

theorem IsCIRMovingRatio.shift (h : IsCIRMovingRatio T f d) (hs : 0 ≤ s) (ht : t ≤ T) :
    IsCIRMovingRatio (t-s) (fun u => f (s+u)) (fun u => d (s+u)) := by
  have hc : MapsTo (fun u => s+u) (Icc 0 (t-s)) (Icc 0 T) :=
    fun u hu => ⟨add_nonneg hs hu.1, (add_le_add_right hu.2 s).trans
      ((add_sub_cancel s t).le.trans ht)⟩
  have ho : MapsTo (fun u => s+u) (Ioo 0 (t-s)) (Ioo 0 T) :=
    fun u hu => ⟨add_pos_of_nonneg_of_pos hs hu.1, (add_lt_add_right hu.2 s).trans_le
      ((add_sub_cancel s t).le.trans ht)⟩
  have hsc : Continuous (fun u : ℝ => s+u) := continuous_const.add continuous_id
  obtain ⟨hf,hfc,hx,hd,M,N,hb,hn⟩ := h
  refine ⟨fun _ hu => hf _ (hc hu),fun x => (hfc x).comp hsc.continuousOn hc,
    fun x => (hx x).comp hsc.continuousOn hc,?_,M,N,fun _ hu => hb _ (hc hu),
    fun _ hu => hn _ (ho hu)⟩
  intro u hu x
  have he : HasDerivAt (fun y : ℝ => s+y) 1 u := (hasDerivAt_id' u).const_add s
  exact ((hd (s+u) (ho hu) x).comp u he).congr_deriv (mul_one _)

end DufetelleMath.MathematicalFinance
