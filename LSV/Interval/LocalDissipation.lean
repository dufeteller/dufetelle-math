/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibreLoss
import LSV.Interval.PriceSource

/-!
# Pointwise coercivity with a singular source

The constant in front of the source depends only on the scalar target.
The remaining expensive term is the square of the logarithmic variance
slope weighted by the calibrated variance ratio.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

def Model.margin (d : Model) := (1-d.rhoStar)/4

theorem Model.margin_pos (d : Model) : 0 < d.margin :=
  div_pos (sub_pos.mpr d.rho_lt) (by norm_num)

private theorem local_form {a w ρ R J u v k l b C s U M : ℝ} (hc : |ρ| ≤ R) (hr : R < 1)
    (ha : 0 < a) (hw : 0 < w) (hm : a ≤ M)
    (hj : (J / (2 * sqrt (a*w)))^2 ≤ C*s) (hb : b^2 + k^2 + l^2 ≤ U) :
    -(a*w/2)*((u+l)*u) + J/2*u + (-(1/2:ℝ)*v^2 + v*b) -
      sqrt (a*w)*u*(k + ρ*v) + (1-R)/4*((sqrt (a*w)*u)^2+v^2) ≤
      3/(1-R)*(C*s + U + M*(w*l^2)) := by
  let r := sqrt (a*w)
  have hp : 0 < r := sqrt_pos.mpr (mul_pos ha hw)
  have he : r^2 = a*w := sq_sqrt (mul_pos ha hw).le
  have h := dissipative_form hc hr (r*u) v (J/(2*r)) k (r/2*l) b
  have hh : (r/2*l)^2 ≤ M*(w*l^2) := by
    rw [mul_pow,div_pow,he]
    linarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hw.le (sq_nonneg l)),
      mul_nonneg (mul_pos ha hw).le (sq_nonneg l)]
  refine le_trans (le_trans (le_of_eq ?_) h) ?_
  · change -(a*w/2)*((u+l)*u) + J/2*u + (-(1/2:ℝ)*v^2 + v*b) -
      r*u*(k + ρ*v) + (1-R)/4*((r*u)^2+v^2) = _
    rw [← he]
    field_simp
    ring
  · rw [div_mul_eq_mul_div 3]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hr).le
    change (J/(2*r))^2 ≤ C*s at hj
    linarith [sq_nonneg b,sq_nonneg l]

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

theorem Target.local_dissipation (H : Target d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → InteriorTest d)
      (v : ι → ℝ) (x S : ℝ), B.Good A.t x → |H.ax (A.t,x)| ≤ H.K →
      ∀ᵐ y ∂(A.fibre v x).law,
        A.t^2 * (A.entropyLoss φ v D H x S y + d.margin * A.dissipation φ v x y) ≤
        3/(1-d.rhoStar)*(C*d.source A.t x S (A.fibre v x).law y +
          A.t^2 * ((2*B.C)*P.R (A.t,y) +
            H.amax * (d.weight A.t x (A.fibre v x).law y * D.l (A.t,x,y)^2))) := by
  obtain ⟨C,hC,h⟩ := H.price_error
  refine ⟨C,hC,fun ι _ A φ v x S hg hx => ?_⟩
  let m := A.fibre v x
  have ha := H.amin_pos.trans_le (H.bounds _ A.ht x).1
  filter_upwards [m.supported,m.ac.ae_le hg.2.2] with y hy hy'
  have hw : 0 < d.weight A.t x m.law y :=
    div_pos (d.V_pos _ A.ht x _ hy) (m.calibrated B x).2.1
  have hf := local_form (u := A.priceScore φ v x y) (v := A.factorGradient φ v x y)
    (d.correlation _ A.ht x _ hy) d.rho_lt ha hw (H.bounds _ A.ht x).2
    (h _ A.ht x S _ hx hw) hy'
  refine (mul_le_mul_of_nonneg_left hf (sq_nonneg A.t)).trans_eq ?_
  dsimp only [Model.source,m]
  ring

end
end LSV.Interval
