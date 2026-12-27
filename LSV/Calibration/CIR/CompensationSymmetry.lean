/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationPair

/-!
# Cancellation of the time term for an even spatial potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

variable {g : ℝ → ℝ} (L : Layer T R)


theorem odd_slope (hg : ContDiff ℝ ∞ g) (he : Function.Even g) :
    Function.Odd (deriv g) := by
  intro x
  have hh := congrFun (shift hg 0) x
  simp only [zero_sub,he _] at hh
  linarith

theorem even_slope (hg : ContDiff ℝ ∞ g) (ho : Function.Odd g) :
    Function.Even (deriv g) := by
  intro x
  have hh := congrFun (shift hg 0) x
  rw [show (fun y => g (0-y)) = -g by ext y; simp [ho y],deriv.neg] at hh
  simpa only [zero_sub,neg_inj] using hh.symm

theorem symmetric (A : Columns T R) (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (z w : Site) : pair A g z w = pair A g w z := by
  have h₁ := odd_slope hg he
  have h₂ := even_slope hg.deriv' h₁
  have h₃ := odd_slope hg.deriv'.deriv' h₂
  have h₄ := even_slope hg.deriv'.deriv'.deriv' h₃
  unfold pair kernel
  rw [show w.2-z.2 = -(z.2-w.2) by ring,he _,h₁ _,h₂ _,h₃ _,h₄ _]
  ring

namespace Layer

theorem zero (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    (∫ w, kernel L.toColumns g x w ∂box T R) = 0 := by
  rw [← test_shift _ hg]
  exact L.terminal _ (hg.comp (contDiff_const.sub contDiff_id))

theorem cancellation (hg : ContDiff ℝ ∞ g) (he : Function.Even g) :
    (∫ z, ∫ w in past z.1, pair L.toColumns g z w ∂box T R ∂box T R) = 0 := by
  refine half_pairing _ (pair_int _ hg) (symmetric _ hg he) (ae_of_all _ fun z => ?_)
  have hh := pair_formula L.toColumns hg z univ
  simp only [Measure.restrict_univ,L.zero hg,L.zero hg.deriv',L.zero hg.deriv'.deriv',
    mul_zero,add_zero] at hh
  exact hh

end Layer

end Compensation

end
end LSV.Calibration.CIR
