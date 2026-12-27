/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorLamperti

/-!
# The transformed drift is bounded on each interior factor window
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {n : ℕ} {a s X Y : ℝ}


theorem slope_smooth (P : Parameters) :
    ContDiffOn ℝ ∞ (deriv (coordinate P)) (Ioi 0) := by
  have hh : ContDiffOn ℝ ∞ (coordinate P) (Ioi 0) :=
    fun _ hy => (coord_smooth P hy).contDiffWithinAt
  exact hh.deriv_of_isOpen isOpen_Ioi (by simp)

theorem second (P : Parameters) (hu : Regular u) (hy : 0 < y) :
    deriv (deriv (u ∘ coordinate P)) y =
      deriv (deriv u) (coordinate P y) * deriv (coordinate P) y^2 +
      deriv u (coordinate P y) * deriv (deriv (coordinate P)) y := by
  have hd : deriv (u ∘ coordinate P) =ᶠ[𝓝 y]
      fun z => deriv u (coordinate P z)*deriv (coordinate P) z := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact deriv_comp z (hu.1.differentiable (by simp) _)
      (coord_deriv P hz).differentiableAt
  have h₁ := ((hu.slope.1.differentiable (by simp) (coordinate P y)).hasDerivAt.comp y
    ((coord_deriv P hy).differentiableAt.hasDerivAt))
  have h₂ := ((slope_smooth P).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
  rw [hd.deriv_eq]
  refine (h₁.mul h₂.hasDerivAt).deriv.trans ?_
  simp only [Function.comp_apply]
  ring

def drift (P : Parameters) (y : ℝ) :=
  P.drift y * deriv (coordinate P) y + P.σ^2*y/2 * deriv (deriv (coordinate P)) y

theorem drift_cont (P : Parameters) : ContinuousOn (drift P) (Ioi 0) := by
  have h : Continuous (Parameters.drift P) := by unfold Parameters.drift; fun_prop
  have hk : ContDiffOn ℝ ∞ (deriv (deriv (coordinate P))) (Ioi 0) :=
    (slope_smooth P).deriv_of_isOpen isOpen_Ioi (by simp)
  exact (h.continuousOn.mul (slope_smooth P).continuousOn).add
    ((show Continuous (fun y : ℝ => P.σ^2*y/2) by fun_prop).continuousOn.mul hk.continuousOn)

theorem bounded_drift (P : Parameters) (hu : Regular u) (hi : interior u) :
    ∃ b : ℝ → ℝ, Measurable b ∧ (∃ K, ∀ y, ‖b y‖ ≤ K) ∧
      ∀ y, coordinate P y ∈ tsupport u → b y = drift P y := by
  classical
  let E := coordinate P ⁻¹' tsupport u
  have he : IsCompact E := precompact P hu hi
  have hp : E ⊆ Ioi 0 := by
    intro y hy
    exact lt_of_not_ge fun hn => (show 0 < coordinate P y from hi hy).ne' (coord_nonpos P hn)
  have hc := (drift_cont P).mono hp
  obtain ⟨K,hK⟩ := he.exists_bound_of_continuousOn hc
  refine ⟨E.indicator (drift P),by
    rw [show E.indicator (drift P) = E.piecewise (drift P) 0 by
      funext y
      by_cases h : y ∈ E <;> simp [h]]
    exact hc.measurable_piecewise continuousOn_const he.measurableSet,
    ⟨|K|,fun y => ?_⟩,fun y hy => indicator_of_mem (show y ∈ E from hy) _⟩
  by_cases h : y ∈ E
  · rw [indicator_of_mem h]
    exact (hK y h).trans (le_abs_self _)
  rw [indicator_of_notMem h,norm_zero]
  exact abs_nonneg _

theorem chain (P : Parameters) (hu : Regular u) (hy : 0 < y) :
    2*P.generator y (deriv (u ∘ coordinate P) y) (deriv (deriv (u ∘ coordinate P)) y) =
      2*drift P y*deriv u (coordinate P y) + deriv (deriv u) (coordinate P y) := by
  rw [second P hu hy,deriv_comp _ (hu.1.differentiable (by simp) _)
    (coord_deriv P hy).differentiableAt,Parameters.generator,drift]
  linear_combination deriv (deriv u) (coordinate P y) * diffusion_one P hy

end InteriorDensity


end
end LSV.Calibration.CIR
