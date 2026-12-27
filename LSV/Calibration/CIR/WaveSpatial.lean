/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveData

/-!
# Two exact spatial derivatives of the oscillatory potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

namespace Frequency
variable (F : Frequency)


def seedX (z : Pt) :=
  F.length z.1 ^ 2 * F.wave cos z * bump₁ z.2 - F.length z.1 * F.wave sin z * bump z.2

theorem phase_x (t x : ℝ) :
    HasDerivAt (F.phase t) (1/F.length t) x :=
  ((hasDerivAt_id' x).div_const _).add_const _

theorem cos_x (t x : ℝ) :
    HasDerivAt (fun y => F.wave cos (t,y)) (-F.wave sin (t,x)/F.length t) x := by
  convert ((F.phase_x t x).cos.const_mul (F.height t)) using 1 <;> try rfl
  unfold wave
  ring

theorem sin_x (t x : ℝ) :
    HasDerivAt (fun y => F.wave sin (t,y)) (F.wave cos (t,x)/F.length t) x := by
  convert ((F.phase_x t x).sin.const_mul (F.height t)) using 1 <;> try rfl
  unfold wave
  ring

theorem spatial (t x : ℝ) :
    HasDerivAt (fun y => F.seed (t,y)) (F.seedX (t,x)) x ∧
    HasDerivAt (fun y => F.seedX (t,y)) (F.mass (t,x)-F.seedX (t,x)) x := by
  rcases le_or_gt t (1/2) with ht|ht
  · simp only [seedX,seed,mass,wave,height,F.length_zero ht,pow_two,zero_mul,sub_zero]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have hp := F.length_pos ht
  have h := (F.cos_x t x).const_mul (F.length t ^ 2)
  have h' := (F.sin_x t x).const_mul (F.length t)
  have hb : HasDerivAt bump (bump₁ x) x := (smooth.differentiable (by simp) x).hasDerivAt
  have hc : HasDerivAt bump₁ (bump₂ x) x := (smooth₁.differentiable (by simp) x).hasDerivAt
  constructor
  · convert h.mul hb using 1 <;> try rfl
    unfold seedX
    field_simp
    ring
  convert (h.mul hc).sub (h'.mul hb) using 1 <;> try rfl
  unfold mass seedX
  field_simp
  ring

theorem seed_compact (t : ℝ) : HasCompactSupport (fun y => F.seed (t,y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2)) ?_
  intro x hx
  exact support (subset_tsupport _ (fun h => hx (by simp [seed,h])))

theorem seedX_compact (t : ℝ) : HasCompactSupport (fun y => F.seedX (t,y)) := by
  have he : (fun y => F.seedX (t,y)) = deriv (fun y => F.seed (t,y)) :=
    funext fun y => (F.spatial t y).1.deriv.symm
  rw [he]
  exact (F.seed_compact t).deriv

end Frequency

end Wave
end
end LSV.Calibration.CIR
