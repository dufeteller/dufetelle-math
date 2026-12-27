/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UnitIntervalPrimitiveBound
import Foundations.Analysis.WeakDerivativeSections

/-! Supremum bounds for the absolutely continuous scalar Sobolev representative. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The locally absolutely continuous representative of a scalar weak
jet has the unit-window Sobolev bound from its value and derivative. -/
theorem exists_weakScalar_unitIntervalBound (f g : ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, g x*φ x) = -(∫ x, f x*deriv φ x)) :
    ∃ F : ℝ → ℝ, f =ᵐ[volume] F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
      (∀ᵐ x ∂volume, deriv F x = g x) ∧
      ∀ a : ℝ, MemLp f 2 (volume.restrict (Ioc a (a+1))) → MemLp g 2 (volume.restrict (Ioc a (a+1))) →
        ∀ x ∈ Icc a (a+1), ‖F x‖ ≤ Real.sqrt (∫ t in a..(a+1), ‖f t‖^2)+
          Real.sqrt (∫ t in a..(a+1), ‖g t‖^2) := by
  obtain ⟨c,he,hac,hd⟩ := LSV.weak_derivative_has_ac_representative f g hf hg hWeak
  let F (t : ℝ) := c+∫ s in 0..t, g s
  refine ⟨F,he,hac,hd,?_⟩
  intro a hf₂ hg₂ x hx
  have hI (p q : ℝ) : IntervalIntegrable g volume p q :=
    intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hp (t : ℝ) (_ : t ∈ Icc a (a+1)) : F t = F a+∫ s in a..t, g s := by
    change c+(∫ s in 0..t, g s) = c+(∫ s in 0..a, g s)+(∫ s in a..t, g s)
    rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a t)]
  have he' : f =ᵐ[volume.restrict (Ioc a (a+1))] F := ae_restrict_of_ae he
  have hF₂ := (memLp_congr_ae he').mp hf₂
  have hF := norm_le_L2_of_unit_intervalPrimitive F g a x hx hp hF₂ hg₂
  have heq : (∫ t in a..(a+1), ‖F t‖^2) = ∫ t in a..(a+1), ‖f t‖^2 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+1),intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
    exact integral_congr_ae (he'.mono fun t ht => congrArg (fun r : ℝ => ‖r‖^2) ht.symm)
  exact hF.trans_eq (by rw [heq])

end DufetelleMath.Analysis
