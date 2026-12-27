/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CIRLoadingTheorem

/-!
# Reciprocal CIR coordinate and parameters of the 3/2 equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries LSV.Interval.Corollaries.Powers
namespace CIRLoading

variable (H : Inputs) {p m y z : ℝ}


def reciprocal (g y : ℝ) := g^2/y

theorem decomposition (hy : 0 < y) :
    variance H y = H.g₁^2*y+2*H.g₁*H.g₂+H.g₂^2*y⁻¹ := by
  unfold variance loading
  field_simp
  ring

theorem minimum (hy : 0 < y) : 4*H.g₁*H.g₂ ≤ variance H y := by
  unfold variance loading
  rw [le_div_iff₀ hy]
  linarith only [sq_nonneg (H.g₁*y-H.g₂)]

theorem minimum_at (h₁ : 0 < H.g₁) (h₂ : 0 < H.g₂) :
    variance H (H.g₂/H.g₁) = 4*H.g₁*H.g₂ := by
  unfold variance loading
  field_simp
  ring

variable {g : ℝ}

theorem involution (hg : 0 < g) (hy : 0 < y) :
    reciprocal g (reciprocal g y) = y := by unfold reciprocal;field_simp

theorem derivatives (g : ℝ) (hy : 0 < y) :
    HasDerivAt (reciprocal g) (-(g^2)/y^2) y ∧
    HasDerivAt (fun z => -(g^2)/z^2) (2*g^2/y^3) y := by
  constructor
  · convert (hasDerivAt_const y (g^2)).div (hasDerivAt_id' y) hy.ne' using 1
    · rfl
    ring
  convert (hasDerivAt_const y (-(g^2))).div (hasDerivAt_pow 2 y)
    (sq_pos_of_pos hy).ne' using 1
  norm_num
  field_simp

theorem transformed_drift (hg : 0 < g) (hy : 0 < y) :
    H.κ*(H.θ-y)*(-(g^2)/y^2)+(H.σ*√y)^2/2*(2*g^2/y^3) =
      H.κ*reciprocal g y-(H.κ*H.θ-H.σ^2)/g^2*(reciprocal g y)^2 := by
  rw [mul_pow,sq_sqrt hy.le]
  unfold reciprocal
  field_simp
  ring

theorem transformed_diffusion (hg : 0 < g) (hy : 0 < y) :
    H.σ*√y*(-(g^2)/y^2) = -(H.σ/g)*(reciprocal g y)^(3/2:ℝ) := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add (show 0 < reciprocal g y by
    unfold reciprocal;positivity),rpow_one,← sqrt_eq_rpow,reciprocal,sqrt_div (sq_nonneg _),
    sqrt_sq hg.le]
  have hs := sqrt_pos_of_pos hy
  field_simp
  rw [sq_sqrt hy.le]

theorem parameters {a b s : ℝ} (ha : 0 < a) (hs : 0 < s) (hg : 0 < g)
    (hb : -s^2/2 < b) :
    let θ := g^2*(b+s^2)/a
    let σ := g*s
    0 < θ ∧ (a*θ-σ^2)/g^2 = b ∧ σ/g = s ∧
      2*a*θ/σ^2 = 2*(1+b/s^2) ∧ 1 < 2*a*θ/σ^2 ∧
      (3 < 2*a*θ/σ^2 ↔ s^2/2 < b) := by
  intro θ σ
  have he : 2*a*θ/σ^2 = 2*(1+b/s^2) := by unfold θ σ;field_simp;ring
  have hp : 0 < b+s^2 := by linarith [sq_pos_of_pos hs]
  refine ⟨by unfold θ;positivity,?_,by unfold σ;field_simp,he,?_,?_⟩
  · unfold θ σ
    field_simp
    ring
  · rw [he]
    field_simp
    linarith
  rw [he]
  field_simp
  constructor <;> intro <;> linarith

end CIRLoading

end
end LSV.Calibration.V5
