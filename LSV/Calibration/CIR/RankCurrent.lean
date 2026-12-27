/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Current

/-!
# Exact finite rank currents in unnormalized physical variables
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


open LSV.Interval (point)

theorem first_fibre (n : ℕ) (t : D.Time) (x : ℝ) :
    Physical.first (F.density n) (t,x) = F.q.q (t,x) * (F.A n).M (F.input n t x) := by
  rw [Physical.first,Calibration.moment,Stage.M,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [F.density_eq n t.2 _ hy]
  ring

theorem tilted_fibre (n : ℕ) (t : D.Time) (x y : ℝ) :
    Physical.tilted (F.density n) ((t,x),y) =
      y*F.density n ((t,x),y)/(F.A n).M (F.input n t x) := by
  change _ / (Physical.first (F.density n) (t,x)/Physical.marginal (F.density n) (t,x)) = _
  have he : Physical.marginal (F.density n) (t,x) = F.q.q (t,x) := (F.marginal n t.2 x).2
  rw [he,F.first_fibre,mul_div_cancel_left₀ _ (F.q.positive _ t.2 _).ne']

theorem action_fibre (n : ℕ) (g : smoothCompactTests) (t : D.Time) (x y : ℝ) (hy : 0 < y) :
    (D.data P).current (F.density n) g ((t,x),y) =
      F.density n ((t,x),y) * (F.A n).action D F.m g (t,F.dual n t,x) y := by
  let m := (F.A n).M (F.input n t x)
  let a := D.a (t,x)
  have ht := Ioc_subset_Icc_self t.2
  have ha : 0 < a := D.H.positive.trans_le (D.H.bounds _ ht _).1
  have hm : 0 < m := (F.A n).M_pos _
  have hw : (t.val,x,y) ∈ (D.data P).domain := ⟨ht,hy⟩
  have hp : (D.data P).priceFlux (F.density n) ((t,x),y) =
      a*y/m * F.density n ((t,x),y) := by
    rw [V5.Data.priceFlux,Physical.calibrated_eq,F.tilted_fibre]
    change a*(y*F.density n ((t,x),y)/m) = _
    ring
  have hh := (D.data P).mixed_eq (z := ((t,x),y)) hw (F.nonnegative n _)
    (a*y/m) (by positivity) hp
  rw [(D.data P).current_eq _ _ _ hp hh]
  congr 1
  have he : D.ρ (t,x)*(P.σ*√y)*√(a*y/m) = D.ρ (t,x)*P.σ*y*√(a/m) := by
    rw [mul_div_right_comm,sqrt_mul (div_pos ha hm).le]
    linear_combination D.ρ (t,x)*P.σ*√(a/m) * sq_sqrt hy.le
  have hv : (P.σ*√y)^2 = P.σ^2*y := by rw [mul_pow,sq_sqrt hy.le]
  unfold V5.Data.operator
  dsimp only [point]
  change _ + (P.σ*√y)^2/2*_ + D.ρ (t,x)*(P.σ*√y)*√(a*y/m)*_ = _
  rw [he,hv]
  rfl

end Sequence

end
end LSV.Calibration.CIR
