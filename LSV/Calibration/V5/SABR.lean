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
# Lognormal SABR with volatility as factor and its square as variance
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
namespace SABR


structure Inputs where
  T : ℝ
  pos : 0 < T
  a : ℝ × ℝ → ℝ
  ma : Measurable a
  σ : ℝ
  hs : 0 < σ
  ρ : ℝ
  hr : |ρ| < 1

variable (H : Inputs) {m y : ℝ} (hm : 4 < m)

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
  b _ := 0
  eta w := H.σ*w.2.2
  V w := w.2.2^2
  rho _ := H.ρ
  ma := H.ma
  mb := measurable_const
  meta' := by fun_prop
  mV := by fun_prop
  mrho := measurable_const
  eta_pos := fun _ _ _ _ hy => mul_pos H.hs hy
  V_pos := fun _ _ _ _ hy => sq_pos_of_pos hy
  correlation := fun _ _ _ _ _ => H.hr

theorem local_bounds : LocalFactorBounds (data H) :=
  local_of_smooth (b := fun _ => 0) (e := fun y => H.σ*y) (r := fun _ => H.ρ)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) contDiffOn_const
    (contDiffOn_const.mul contDiffOn_id) contDiffOn_const

/-- Only the analytic properties of the common two-power potential are reused. -/
def reference : Interval.Multiplicative :=
  ⟨H.T,H.pos,H.a,H.ma,1,1,H.σ,one_pos,one_pos,H.hs,fun _ => H.ρ,measurable_const,
    |H.ρ|,H.hr,fun _ _ _ => le_rfl⟩

def cost (m : ℝ) := 1+m*(m-1)*H.σ^2/2+m*(m+1)*H.σ^2/2

include hm in
theorem generator (hy : 0 < y) :
    (H.σ*y)^2/2*W₂ m m y + W m m y ≤ cost H m * W m m y := by
  have he : (H.σ*y)^2/2*W₂ m m y =
      m*(m-1)*H.σ^2/2*y^m + m*(m+1)*H.σ^2/2*y^(-m) := by
    unfold W₂
    rw [rpow_sub_one hy.ne' (m-1),rpow_sub_one hy.ne' (-m-1),
      rpow_sub_one hy.ne' m,rpow_sub_one hy.ne' (-m)]
    field_simp
  have hp : 0 < m := by linarith
  have hb : 0 < m-1 := by linarith
  have hl : y^m ≤ W m m y := large hy
  have hs : y^(-m) ≤ W m m y := small hy
  rw [he,cost]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ m*(m-1)*H.σ^2/2),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m*(m+1)*H.σ^2/2)]

def potential : Potential (data H) :=
  let P := Multiplicative.potential (reference H) (show 2 < m by linarith)
  { U := P.U, Ut := P.Ut, Uy := P.Uy, Uyy := P.Uyy, R := P.R
    mU := P.mU, mt := P.mt, my := P.my, myy := P.myy, mR := P.mR
    continuous := P.continuous, dt := P.dt, dy := P.dy, dyy := P.dyy
    C := cost H m
    C_pos := by
      have hp : 0 < m := by linarith
      have hb : 0 < m-1 := by linarith
      unfold cost
      positivity
    lower := P.lower, upper := P.upper, proper := P.proper
    drift := by
      intro t ht x y hy
      change 0+0*_+(H.σ*y)^2/2*W₂ m m y + W m m y ≤ cost H m * W m m y
      rw [zero_mul,zero_add,zero_add]
      exact generator H hm hy
    rate := P.rate, rate_pos := P.rate_pos, G := P.G, integrable := P.integrable
    majorant := P.majorant, alpha := P.alpha, alpha_pos := P.alpha_pos
    envelope := P.envelope }

end SABR

end
end LSV.Calibration.V5
