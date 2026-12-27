/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorEstimate

/-!
# Smooth change to constant diffusion on compact interior tests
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


def inverse (P : Parameters) (s : ℝ) := (s*P.σ/2)^2

theorem inverse_coord (P : Parameters) (hy : 0 ≤ y) :
    inverse P (coordinate P y) = y := by
  rw [inverse,coordinate,div_mul_cancel₀ _ P.hs.ne',mul_div_cancel_left₀ _ two_ne_zero,sq_sqrt hy]

theorem coord_nonpos (P : Parameters) (hy : y ≤ 0) : coordinate P y = 0 := by
  simp [coordinate,Real.sqrt_eq_zero_of_nonpos hy]

theorem coord_cont (P : Parameters) : Continuous (coordinate P) := by
  unfold coordinate
  fun_prop

theorem coord_deriv (P : Parameters) (hy : 0 < y) :
    HasDerivAt (coordinate P) (1/(P.σ*√y)) y := by
  convert ((Real.hasDerivAt_sqrt hy.ne').const_mul 2).div_const P.σ using 1
  · rfl
  ring

theorem coord_smooth (P : Parameters) (hy : 0 < y) :
    ContDiffAt ℝ ∞ (coordinate P) y :=
  (contDiffAt_const.mul (contDiffAt_id.sqrt hy.ne')).div_const _

def interior (u : ℝ → ℝ) := tsupport u ⊆ Ioi 0

theorem away (hu : interior u) (P : Parameters) (hy : y ≤ 0) :
    (u ∘ coordinate P) =ᶠ[𝓝 y] 0 := by
  have he : coordinate P y ∉ tsupport u := fun h =>
    (show 0 < coordinate P y from hu h).ne' (coord_nonpos P hy)
  exact (notMem_tsupport_iff_eventuallyEq.mp he).comp_tendsto
    (coord_cont P).continuousAt.tendsto

theorem precompact (P : Parameters) (hu : Regular u) (hi : interior u) :
    IsCompact (coordinate P ⁻¹' tsupport u) := by
  refine ((show IsCompact (tsupport u) from hu.2).image
    (show Continuous (inverse P) by unfold inverse; fun_prop)).of_isClosed_subset
    ((isClosed_tsupport _).preimage (coord_cont P)) ?_
  intro y hy
  have hp : 0 < y := lt_of_not_ge fun hn =>
    (show 0 < coordinate P y from hi hy).ne' (coord_nonpos P hn)
  exact ⟨coordinate P y,hy,inverse_coord P hp.le⟩

theorem composite (P : Parameters) (hu : Regular u) (hi : interior u) :
    Regular (u ∘ coordinate P) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    rcases lt_or_ge 0 y with h|h
    · exact hu.1.contDiffAt.comp y (coord_smooth P h)
    exact contDiffAt_const.congr_of_eventuallyEq (away hi P h)
  · refine (precompact P hu hi).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ ((isClosed_tsupport _).preimage (coord_cont P)))
    exact fun _ h => subset_tsupport _ h

theorem diffusion_one (P : Parameters) (hy : 0 < y) :
    P.σ^2*y*deriv (coordinate P) y^2 = 1 := by
  have hs := P.hs
  have hr := Real.sqrt_pos_of_pos hy
  rw [(coord_deriv P hy).deriv,div_pow,one_pow,mul_pow,Real.sq_sqrt hy.le]
  field_simp

theorem noise_one (P : Parameters) (hy : 0 < y) :
    P.σ*√y*deriv (coordinate P) y = 1 := by
  rw [(coord_deriv P hy).deriv,one_div,mul_inv_cancel₀
    (mul_pos P.hs (Real.sqrt_pos_of_pos hy)).ne']

end InteriorDensity


end
end LSV.Calibration.CIR
