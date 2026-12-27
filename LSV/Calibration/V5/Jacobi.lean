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
# Jacobi variance, its two boundaries and the effective correlation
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
namespace Jacobi


structure Inputs where
  T : ℝ
  pos : 0 < T
  a : ℝ × ℝ → ℝ
  ma : Measurable a
  lo : ℝ
  hi : ℝ
  θ : ℝ
  hl : 0 ≤ lo
  left : lo < θ
  right : θ < hi
  κ : ℝ
  hk : 0 < κ
  σ : ℝ
  hs : 0 < σ
  ρ : ℝ
  hr : |ρ| < 1

variable (H : Inputs) {y : ℝ}

def I := Ioo H.lo H.hi
def L (y : ℝ) := y-H.lo
def R (y : ℝ) := H.hi-y
def width := H.hi-H.lo
def divisor := (√H.hi-√H.lo)^2
def χ := width H / divisor H
def J (y : ℝ) := L H y * R H y / divisor H
def J' (y : ℝ) := (R H y - L H y) / divisor H
def corr (y : ℝ) := H.ρ*√(J H y / y)
def gap := 1-|H.ρ|

theorem gap_pos : 0 < gap H := sub_pos.mpr H.hr
theorem lt : H.lo < H.hi := H.left.trans H.right
theorem hi_pos : 0 < H.hi := H.hl.trans_lt (lt H)
theorem width_pos : 0 < width H := sub_pos.mpr (lt H)
theorem divisor_pos : 0 < divisor H :=
  sq_pos_of_pos (sub_pos.mpr (sqrt_lt_sqrt H.hl (lt H)))
theorem χ_pos : 0 < χ H := div_pos (width_pos H) (divisor_pos H)
theorem pos (hy : y ∈ I H) : 0 < y := H.hl.trans_lt hy.1
theorem lower (hy : y ∈ I H) : 0 < L H y := sub_pos.mpr hy.1
theorem upper (hy : y ∈ I H) : 0 < R H y := sub_pos.mpr hy.2
theorem sum (y : ℝ) : L H y + R H y = width H := by unfold L R width;ring
theorem J_pos (hy : y ∈ I H) : 0 < J H y :=
  div_pos (mul_pos (lower H hy) (upper H hy)) (divisor_pos H)

theorem identity (y : ℝ) :
    divisor H * (y - J H y) = (y-√(H.lo*H.hi))^2 := by
  rw [J,mul_sub,mul_div_cancel₀ _ (divisor_pos H).ne',sqrt_mul H.hl]
  unfold L R divisor
  rw [sub_sq,sub_sq,mul_pow,sq_sqrt H.hl,sq_sqrt (hi_pos H).le]
  ring

theorem J_le (y : ℝ) : J H y ≤ y :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [identity]; positivity) (divisor_pos H))

theorem corr_le (hy : y ∈ I H) : |corr H y| ≤ |H.ρ| := by
  rw [corr,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sqrt_le_one.mpr
    ((div_le_iff₀ (pos H hy)).mpr (by simpa using J_le H y)))

def data : Data where
  T := H.T
  T_pos := H.pos
  I := I H
  isOpen := isOpen_Ioo
  interval := ordConnected_Ioo
  left := (H.lo+H.θ)/2
  right := (H.θ+H.hi)/2
  lt := by linarith [lt H]
  segment := fun y hy => ⟨by linarith [hy.1,H.left],by linarith [hy.2,H.right]⟩
  a := H.a
  b w := H.κ*(H.θ-w.2.2)
  eta w := H.σ*√(J H w.2.2)
  V w := w.2.2
  rho w := corr H w.2.2
  ma := H.ma
  mb := by fun_prop
  meta' := by unfold J L R; fun_prop
  mV := by fun_prop
  mrho := by unfold corr J L R; fun_prop
  eta_pos := fun _ _ _ _ hy => mul_pos H.hs (sqrt_pos_of_pos (J_pos H hy))
  V_pos := fun _ _ _ _ hy => pos H hy
  correlation := fun _ _ _ _ hy => (corr_le H hy).trans_lt H.hr

theorem local_bounds : LocalFactorBounds (data H) := by
  have hj : ContDiffOn ℝ 1 (J H) (I H) := by unfold J L R; fun_prop
  exact local_of_smooth (b := fun y => H.κ*(H.θ-y)) (e := fun y => H.σ*√(J H y))
    (r := corr H) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
    (contDiffOn_const.mul (hj.sqrt fun _ hy => (J_pos H hy).ne'))
    (contDiffOn_const.mul ((hj.div contDiffOn_id (fun _ hy => (pos H hy).ne')).sqrt
      fun _ hy => (div_pos (J_pos H hy) (pos H hy)).ne'))

end Jacobi


end
end LSV.Calibration.V5
