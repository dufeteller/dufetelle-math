/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicEight

/-!
# Extension of the vertical test through the boundary of the CIR ray
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open LSV.Interval (Point Cylinder Model testDx testDy testDx_spec testDy_spec)
open SmoothCut (θ C)
namespace Tensor
variable {D : Market} {P : Parameters} {n : ℕ} {u v : ℝ → ℝ} {ν y : ℝ}


def lift (ν : ℝ) (n : ℕ) (y : ℝ) :=
  if n = 0 then y/(1+y*smoothTransition (4*y+2)) else SmoothCut.cut ν (Flux.radius n) y

theorem smooth (ν : ℝ) (n : ℕ) : ContDiff ℝ ∞ (lift ν n) := by
  unfold lift
  by_cases hn : n = 0
  · simp only [hn,ite_true]
    have hs : ContDiff ℝ ∞ (fun x : ℝ => smoothTransition (4*x+2)) :=
      smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 4*x+2))
    refine contDiff_id.div (contDiff_const.add (contDiff_id.mul hs)) ?_
    intro x
    change 1 + x * smoothTransition (4*x+2) ≠ 0
    by_cases h : 4*x+2 ≤ 0
    · simp [smoothTransition.zero_of_nonpos h]
    have hu := smoothTransition.nonneg (4*x+2)
    have hv := smoothTransition.le_one (4*x+2)
    nlinarith
  simp only [hn,ite_false]
  exact SmoothCut.smooth_cut ν (Flux.radius n)

theorem agree (ν : ℝ) (n : ℕ) (hy : 0 ≤ y) :
    lift ν n =ᶠ[𝓝 y] θ ν n := by
  filter_upwards [lt_mem_nhds (show -(1/4:ℝ) < y by linarith)] with z hz
  simp [lift,θ,smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*z+2)]

theorem zero (ν : ℝ) (n : ℕ) : θ ν n 0 = 0 := by
  simp [θ,SmoothCut.cut,SmoothCut.near (ν := ν) (show (0:ℝ) < 1 by norm_num)]

theorem lift_bound (hν : 0 < ν) (n : ℕ) (hy : 0 ≤ y) :
    ‖lift ν n y‖ ≤ C ν := by
  rw [(agree ν n hy).eq_of_nhds]
  rcases hy.eq_or_lt with h|h
  · rw [← h,zero,norm_zero]
    exact (SmoothCut.pos _).le
  obtain ⟨hl,hu⟩ := (SmoothCut.level_bounds hν n h).1
  rwa [Real.norm_of_nonneg hl]

def Bounded (f : ℝ → ℝ) := ∃ K : ℝ, ∀ y > 0, ‖f y‖ ≤ K

theorem bounds (hν : 0 < ν) (n : ℕ) :
    Bounded (lift ν n) ∧ Bounded (deriv (lift ν n)) ∧ Bounded (deriv (deriv (lift ν n))) := by
  obtain ⟨K,hK⟩ := SmoothCut.θ_second n ν
  refine ⟨⟨C ν,fun y hy => lift_bound hν n hy.le⟩,⟨C ν/Flux.radius n,?_⟩,⟨K,?_⟩⟩
  · intro y hy
    rw [(agree ν n hy.le).deriv_eq,Real.norm_eq_abs]
    exact (SmoothCut.θ_bounds n hν hy).1
  intro y hy
  rw [(agree ν n hy.le).deriv.deriv_eq,Real.norm_eq_abs]
  exact hK y hy

end Tensor

end
end LSV.Calibration.CIR
