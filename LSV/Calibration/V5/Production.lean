/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Dissipation
import LSV.Calibration.V5.Coefficients
import LSV.Calibration.V5.Fibre

/-!
# Entropy production on one conditional law

The scalar forcing is independent of the trial density. The constants
are chosen before the date, price, rank and parameter. In particular
the correlation gap is a function of all three coordinates.
-/

open MeasureTheory Set Real
open LSV.Interval (Point)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d}


def Target.priceCost (A : Target d) := 3 * ((1+A.K^2+A.amax^2)/A.amin)

theorem Target.priceCost_pos (A : Target d) : 0 < A.priceCost := by
  have := A.amin_pos
  unfold priceCost
  positivity

theorem Target.numerator (A : Target d) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x S b : ℝ)
    (hx : |b| ≤ A.K) :
    let a := d.a (t,x)
    3 * ((b+a+a*S)^2 / (4*a)) ≤ A.priceCost * (1+S^2) := by
  let a := d.a (t,x)
  have h₀ := A.amin_pos
  have ha : 0 < a := h₀.trans_le (A.bounds _ ht x).1
  have ha' : a ≤ A.amax := (A.bounds _ ht x).2
  have hb : b^2 ≤ A.K^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hu := pow_le_pow_left₀ ha.le ha' 2
  have hs : (b+a+a*S)^2 ≤ 4*(1+A.K^2+A.amax^2)*(1+S^2) := by
    linarith [sq_nonneg (b-a),sq_nonneg (b-a*S),sq_nonneg (a-a*S),
      mul_le_mul_of_nonneg_right hu (sq_nonneg S),sq_nonneg S,sq_nonneg (A.K*S),
      sq_nonneg A.K,sq_nonneg A.amax,sq_nonneg (A.amax*S)]
  have hv := mul_le_mul_of_nonneg_left (show A.amin ≤ a from (A.bounds _ ht x).1)
    (by positivity : 0 ≤ 4*(1+A.K^2+A.amax^2)*(1+S^2))
  change 3 * ((b+a+a*S)^2 / (4*a)) ≤ 3 * ((1+A.K^2+A.amax^2)/A.amin) * (1+S^2)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hs h₀.le]

def Directions.production (D : Directions d) (M ax S u v : ℝ) (z : Point) :=
  let a := d.a (z.1,z.2.1)
  let c := sqrt (a * (d.normalized z / M))
  (-(1/2:ℝ))*(u^2 + 2*d.rho z*u*v + v^2) +
    u*((ax+a+a*S)/(2*c) - c*D.l z/2 - D.mixed z) + v*D.drift z

def Bounds.source (B : Bounds P D) (t S : ℝ) :=
  (t^2 * (1+S^2))^(conjExponent B.h) / conjExponent B.h

theorem Bounds.source_nonneg (B : Bounds P D) (t S : ℝ) : 0 ≤ B.source t S := by
  have := (Real.HolderConjugate.conjExponent B.one_lt).symm.pos
  unfold source
  positivity

theorem Bounds.cost_parts (B : Bounds P D) {z : Point} (hz : z ∈ d.domain)
    {M : ℝ} :
    let w := d.normalized z / M
    let ω := d.gap z
    (ω*w)^(-B.h) + (ω*d.eta z^2)^(-B.h) +
      (D.drift z^2 + D.mixed z^2 + w * D.l z^2) / ω ≤ B.cost B.h M z := by
  have hv : 0 < d.normalized z := div_pos (d.V_pos _ hz.1 _ _ hz.2) (d.scale.positive _)
  unfold cost
  dsimp only
  linarith only [Real.rpow_nonneg hv.le B.h,Real.rpow_nonneg (inv_nonneg.mpr hv.le) B.h,
    Real.rpow_nonneg (by positivity : 0 ≤ |d.b z| + d.eta z^2) B.h]

private theorem raw_cost {a w ω k b ℓ A : ℝ} (ha : a ≤ A) (ha' : 0 < a)
    (hw : 0 < w) (ho : 0 < ω) :
    (3*(a*w*ℓ^2/4 + k^2) + b^2) / ω ≤
      (3+A) * ((b^2+k^2+w*ℓ^2)/ω) := by
  have hp := ha'.trans_le ha
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ho.le
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ w*ℓ^2),
    show 0 ≤ A*w*ℓ^2 by positivity, show 0 ≤ A*b^2 by positivity,
    show 0 ≤ A*k^2 by positivity, sq_nonneg b, show 0 ≤ w*ℓ^2 by positivity]

def Target.factorCost (A : Target d) :=
  A.priceCost + d.T^2 * (3+A.amax) + 8

theorem Target.amax_pos (A : Target d) : 0 < A.amax :=
  A.amin_pos.trans_le (A.bounds 0 (left_mem_Icc.mpr d.T_pos.le) 0).1 |>.trans_le
    (A.bounds 0 (left_mem_Icc.mpr d.T_pos.le) 0).2

theorem Target.factorCost_pos (A : Target d) : 0 < A.factorCost := by
  have := A.amax_pos
  have := A.priceCost_pos
  unfold factorCost
  positivity

private theorem combine {r e k a b c t S C : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ e) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hC : r + e + k ≤ C) (hF : t ≤ a*(r+S) + b*k) :
    t + c*(1+e) ≤ (a+b+c)*(1+C) + a*S := by
  have hh := mul_le_mul_of_nonneg_left hC (show 0 ≤ a+b+c by positivity)
  linarith only [hF,hh, ha,hb, mul_nonneg ha he,mul_nonneg ha hk,mul_nonneg hb hr,
    mul_nonneg hb he,mul_nonneg hc hr,mul_nonneg hc hk]

theorem Bounds.production_bound (B : Bounds P D) (A : Target d)
    {t x y M ax : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I)
    (hm : 0 < M) (hx : |ax| ≤ A.K) (S u v : ℝ) :
    let z := (t,x,y)
    t^2 * (D.production M ax S u v z + d.gap z/4 * (u^2+v^2)) +
      8*(d.gap z*d.eta z^2)⁻¹ ≤
      A.factorCost * (1+B.cost B.h M z) + A.priceCost * B.source t S := by
  let z := (t,x,y)
  let a := d.a (t,x)
  let w := d.normalized z / M
  let ω := d.gap z
  have hz : z ∈ d.domain := ⟨ht,hy⟩
  have ho : 0 < ω := (d.gap_bounds hz).1
  have hw : 0 < w := div_pos (div_pos (d.V_pos _ ht _ _ hy) (d.scale.positive _)) hm
  have ha : 0 < a := A.amin_pos.trans_le (A.bounds _ ht x).1
  have hp := A.priceCost_pos
  have hA := A.amax_pos
  have hη : 0 < d.eta z := d.eta_pos _ ht _ _ hy
  have hi := inv_pos.mpr (mul_pos ho (sq_pos_of_pos hη))
  have he : (ω*d.eta z^2)⁻¹ ≤ 1 + (ω*d.eta z^2)^(-B.h) := by
    rw [rpow_neg (by positivity),← inv_rpow (by positivity)]
    rcases le_total (ω*d.eta z^2)⁻¹ 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    exact (self_le_rpow_of_one_le h B.one_lt.le).trans (le_add_of_nonneg_left zero_le_one)
  dsimp only
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))).trans ?_
  refine combine (a := A.priceCost) (b := d.T^2 * (3+A.amax)) (r := (ω*w)^(-B.h)) (k := (D.drift z^2 + D.mixed z^2 + w*D.l z^2)/ω)
    (by positivity) (by positivity) (by positivity) hp.le (by positivity) (by norm_num)
    (B.cost_parts hz (M := M)) ?_
  refine (mul_le_mul_of_nonneg_left (weighted_dissipation (d.correlation t ht x y hy) ha hw
    u v (ax+a+a*S) (D.l z) (D.mixed z) (D.drift z)) (sq_nonneg t)).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (A.numerator ht x S ax hx)
      (mul_pos ho hw).le) (sq_nonneg t)).trans ?_
    rw [show t^2 * (A.priceCost * (1+S^2)/(ω*w)) =
      A.priceCost * (t^2 * (1+S^2)/(ω*w)) by ring]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (scalar_error B.one_lt ho hw t S).trans
      (add_le_add_left (div_le_self (by positivity) B.one_lt.le) _)
  · rw [mul_assoc (d.T^2)]
    exact mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2)
      (raw_cost (A.bounds _ ht x).2 ha hw ho) (by positivity) (sq_nonneg _)

theorem Bounds.abs_production (B : Bounds P D) (A : Target d)
    {t x y M ax : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I)
    (hm : 0 < M) (hx : |ax| ≤ A.K) (S u v : ℝ) :
    let z := (t,x,y)
    ‖t^2 * D.production M ax S u v z‖ ≤
      A.factorCost * (1+B.cost B.h M z) + A.priceCost * B.source t S + 2*t^2*(u^2+v^2) := by
  let z := (t,x,y)
  have h := B.production_bound (x := x) A ht hy hm hx S u v
  have hn := B.production_bound (x := x) A ht hy hm hx S (-u) (-v)
  have hρ := d.correlation t ht x y hy
  have he := LSV.Interval.correlation_lower (ρ := -d.rho z) (R := 1)
    (by rw [abs_neg]; exact hρ.le) u v
  have ho : 0 < d.gap z := sub_pos.mpr hρ
  have hη : 0 < d.eta z := d.eta_pos _ ht _ _ hy
  have hp := mul_nonneg (sq_nonneg t) (show 0 ≤ d.gap z * (u^2+v^2) by positivity)
  have hi : 0 < (d.gap z * d.eta z^2)⁻¹ := by positivity
  have eq : D.production M ax S u v z + D.production M ax S (-u) (-v) z =
      -(u^2+2*d.rho z*u*v+v^2) := by unfold Directions.production; ring
  dsimp only at h hn ⊢
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t),congrArg (t^2 * ·) eq,hn,hi,hp]
  linarith only [h,hi,hp,show 0 ≤ t^2*(u^2+v^2) by positivity]

theorem Bounds.entropy_production (B : Bounds P D) (A : Target d)
    {t x y M ax : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I)
    (hm : 0 < M) (hx : |ax| ≤ A.K) (S u g : ℝ) :
    let z := (t,x,y)
    let v := d.eta z * g
    2*t*|g| + t^2 * D.production M ax S u v z + t^2/8*(d.gap z * (u^2+v^2)) ≤
      A.factorCost * (1+B.cost B.h M z) + A.priceCost * B.source t S := by
  let z := (t,x,y)
  have ho := (d.gap_bounds (w := z) ⟨ht,hy⟩).1
  have he := entropy_absorption ho (d.eta_pos _ ht x _ hy) t g
  have h := B.production_bound (x := x) A ht hy hm hx S u (d.eta z * g)
  dsimp only at h ⊢
  linarith only [he,h,show 0 ≤ t^2*d.gap z*u^2 by positivity]

end
end LSV.Calibration.V5
