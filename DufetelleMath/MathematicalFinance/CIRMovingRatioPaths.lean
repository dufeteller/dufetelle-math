/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightReference
import DufetelleMath.MathematicalFinance.CIRMassPriceProfiles

/-! Bounded continuous score and reaction paths produce a moving test ratio. -/
open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {T : ℝ} (hT : 0 < T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "W" => C(Θ,BC)
local notation "z[" t "]" => projIcc 0 T hT.le t

theorem isCIRMovingRatio_of_paths (f : ℝ → ℝ → ℝ) (L q : W) {M : ℝ}
    (hs : ∀ t ∈ Θ, ContDiff ℝ ∞ (f t))
    (hb : ∀ t ∈ Θ, ∀ x, ‖f t x‖ ≤ M ∧ ‖deriv (f t) x‖ ≤ M)
    (hc : ∀ x, ContinuousOn (fun t => f t x) Θ)
    (hx : ∀ t : Θ, ∀ x, deriv (f t.val) x = -L t x * f t.val x)
    (hd : ∀ t : Θ, 0 < t.val → ∀ x,
      HasDerivAt (fun s => f s x) (q t x * f t.val x) t.val)
    : IsCIRMovingRatio T f (fun t x => q z[t] x * f t x) := by
  let d := fun t x => q z[t] x * f t x
  have hder (x : ℝ) : ContinuousOn (fun t => deriv (f t) x) Θ := by
    have hL : Continuous (fun t => L z[t] x) := by
      let ev : BC →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
      exact ev.continuous.comp (L.continuous.comp continuous_projIcc)
    refine (hL.neg.continuousOn.mul (hc x)).congr ?_
    intro t ht
    change deriv (f t) x = - L z[t] x * f t x
    rw [projIcc_of_mem hT.le ht]
    exact hx ⟨t,ht⟩ x
  have ht' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) :
      HasDerivAt (fun s => f s x) (d t x) t := by
    unfold d
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]
    exact hd ⟨t,Ioo_subset_Icc_self ht⟩ ht.1 x
  have hN (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) : ‖d t x‖ ≤ ‖q‖*M := by
    unfold d
    rw [norm_mul]
    exact mul_le_mul (((q z[t]).norm_coe_le_norm x).trans (q.norm_coe_le_norm _))
      (hb t (Ioo_subset_Icc_self ht) x).1 (norm_nonneg _) (norm_nonneg q)
  exact ⟨hs,hc,hder,ht',M,‖q‖*M,hb,hN⟩

end DufetelleMath.MathematicalFinance
