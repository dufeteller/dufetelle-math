/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Production

/-!
# Uniform absorption of the mixed term under the correlation gap
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (w : Inputs ι) (B : Barrier A.P A.U)

theorem absorb_cross (hp : B.Polynomial) {a ρ r : ℝ} (ha : 0 < a) (hr : |ρ| ≤ r) :
    |ρ*A.P.σ*√(a/A.M w)*A.cross w B| ≤
      r*(a*A.X w + A.P.σ^2*A.I w B)/2 := by
  have hm := A.M_pos w
  have hx := A.X_nonneg w
  have hi := A.I_nonneg w B
  have hh : |A.P.σ*√(a/A.M w)*A.cross w B| ≤ (a*A.X w + A.P.σ^2*A.I w B)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt (div_pos ha hm).le]
    refine (mul_le_mul_of_nonneg_left (A.cross_bound w B hp) (by positivity :
      0 ≤ A.P.σ^2 * (a/A.M w))).trans ?_
    rw [show A.P.σ^2*(a/A.M w)*(A.M w*A.X w*A.I w B) =
      (a*A.X w)*(A.P.σ^2*A.I w B) by field_simp]
    nlinarith only [sq_nonneg (a*A.X w - A.P.σ^2*A.I w B)]
  rw [mul_assoc ρ,mul_assoc ρ,abs_mul,mul_div_assoc]
  exact mul_le_mul hr hh (abs_nonneg _) ((abs_nonneg _).trans hr)

def extra := (A.slice w).L / A.M w * A.bias w^2

theorem Z_nonneg : 0 ≤ A.extra w := mul_nonneg
  (div_pos (A.slice w).L_pos (A.M_pos w)).le (sq_nonneg _)

theorem Z_weighted (hw : A.U.mode = .weighted) :
    A.extra w = (A.center w.1 w.2.1 hw w.2.2).Z := by
  erw [extra,Center.Z,center,(A.horizontal w.1 w.2.1).center_d]
  rfl

theorem edge_square {a ρ : ℝ} (ha : 0 < a) (hr : |ρ| ≤ 1) :
    (ρ*A.P.σ*√(a/A.M w)*(A.bias w*A.edgeMass w))^2 ≤
      A.P.σ^2*a*(A.P.ν+1)^2*A.extra w := by
  have hm := A.M_pos w
  have hl := (A.slice w).L_pos
  have ht := (A.slice w).L_le_one
  have he := A.edgeMass_bound w
  have hρ : ρ^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg ρ) hr 2
  have hb : A.edgeMass w^2 ≤ (A.P.ν+1)^2*(A.slice w).L := by
    refine (pow_le_pow_left₀ he.1 he.2 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (div_pos ha hm).le,mul_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)) (div_pos ha hm).le)
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
  unfold extra
  field_simp

theorem absorb_edge {a ρ δ : ℝ} (ha : 0 < a) (hr : |ρ| ≤ 1) (hδ : 0 < δ) :
    |ρ*A.P.σ*√(a/A.M w)*(A.bias w*A.edgeMass w)| ≤
      δ*a*A.extra w + A.P.σ^2*(A.P.ν+1)^2/(4*δ) := by
  have hz := A.Z_nonneg w
  have hb := A.edge_square w ha hr
  let u := ρ*A.P.σ*√(a/A.M w)*(A.bias w*A.edgeMass w)
  have he := sq_nonneg (|u| - 2*δ*a*A.extra w)
  rw [sub_sq,sq_abs] at he
  by_cases h : a*A.extra w = 0
  · have hh : u^2 ≤ 0 := hb.trans (by
      rw [show A.P.σ^2*a*(A.P.ν+1)^2*A.extra w = A.P.σ^2*(A.P.ν+1)^2*(a*A.extra w) by ring,h]
      simp)
    rw [show ρ*A.P.σ*√(a/A.M w)*(A.bias w*A.edgeMass w) = 0 from
      sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)),abs_zero]
    positivity
  have hpos : 0 < a*A.extra w := lt_of_le_of_ne (by positivity) (Ne.symm h)
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_add,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*δ)]
  unfold u at he
  linarith only [he,hb]

end Stage

end
end LSV.Calibration.CIR
