/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ModelComparison
import LSV.Calibration.V5.MultiplicativeTheorem

/-!
# Heston, reciprocal and mixed loadings on the positive CIR coordinate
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


structure Inputs where
  T : ℝ
  pos : 0 < T
  a : ℝ × ℝ → ℝ
  ma : Measurable a
  κ : ℝ
  θ : ℝ
  σ : ℝ
  hk : 0 < κ
  ht : 0 < θ
  hs : 0 < σ
  ρ : ℝ
  hr : |ρ| < 1
  g₁ : ℝ
  g₂ : ℝ
  left : 0 ≤ g₁
  right : 0 ≤ g₂
  live : 0 < g₁+g₂

variable (H : Inputs) {p m y z : ℝ}

def index := 2*H.κ*H.θ/H.σ^2

def loading (y : ℝ) := H.g₁*y+H.g₂
def variance (y : ℝ) := (loading H y)^2/y

theorem positive (hy : 0 < y) : 0 < loading H y := by
  rcases H.left.eq_or_lt with h|h
  · unfold loading
    rw [← h,zero_mul,zero_add]
    linarith [H.live]
  exact add_pos_of_pos_of_nonneg (mul_pos h hy) H.right

theorem loading_eq (hy : 0 < y) :
    loading H y / √y = H.g₁*√y+H.g₂/√y := by
  rw [div_eq_iff (sqrt_pos_of_pos hy).ne',add_mul,div_mul_cancel₀ _ (sqrt_pos_of_pos hy).ne',
    mul_assoc,mul_self_sqrt hy.le]
  rfl

theorem variance_eq (hy : 0 < y) :
    variance H y = (H.g₁*√y+H.g₂/√y)^2 := by
  rw [← loading_eq H hy,div_pow,sq_sqrt hy.le]
  rfl

theorem ratio_bound (hy : 0 < y) (hz : 0 < z) :
    variance H y / variance H z ≤ max (y/z) (z/y) := by
  have ha := positive H hy
  have hb := positive H hz
  have hl := H.left
  have hr := H.right
  unfold variance
  rcases le_total y z with h|h
  · refine le_trans ?_ (le_max_right ..)
    have hu : loading H y ≤ loading H z :=
      add_le_add_left (mul_le_mul_of_nonneg_left h hl) _
    field_simp
    exact pow_le_pow_left₀ ha.le hu _
  refine le_trans ?_ (le_max_left ..)
  have hu : loading H y*z ≤ loading H z*y := by
    unfold loading
    nlinarith
  have hv := pow_le_pow_left₀ (mul_nonneg ha.le hz.le) hu 2
  rw [mul_pow,mul_pow] at hv
  field_simp
  nlinarith only [hv]

def data : Data where
  T := H.T
  T_pos := H.pos
  I := Ioi 0
  isOpen := isOpen_Ioi
  interval := ordConnected_Ioi
  left := 1
  right := 2
  lt := by norm_num
  segment := fun _ h => zero_lt_one.trans_le h.1
  a := H.a
  b w := H.κ*(H.θ-w.2.2)
  eta w := H.σ*√w.2.2
  V w := variance H w.2.2
  rho _ := H.ρ
  ma := H.ma
  mb := by fun_prop
  meta' := by fun_prop
  mV := by unfold variance loading;fun_prop
  mrho := measurable_const
  eta_pos := fun _ _ _ _ hy => mul_pos H.hs (sqrt_pos_of_pos hy)
  V_pos := fun _ _ _ _ hy => div_pos (sq_pos_of_pos (positive H hy)) hy
  correlation := fun _ _ _ _ _ => H.hr

theorem local_bounds : LocalFactorBounds (data H) :=
  local_of_smooth (b := fun y => H.κ*(H.θ-y)) (e := fun y => H.σ*√y) (r := fun _ => H.ρ)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by fun_prop)
    (contDiffOn_const.mul (contDiffOn_id.sqrt fun _ hy => ne_of_gt hy)) contDiffOn_const

end CIRLoading

end
end LSV.Calibration.V5
