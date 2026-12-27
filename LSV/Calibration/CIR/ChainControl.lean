/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainSection

/-!
# Localized control by the two logarithmic derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}


variable {s r E : ℝ → ℝ}

theorem anchor_square {w u v p q b : ℝ} (hu : u ∈ Icc 0 b) (hv : v ∈ Icc 0 b) :
    (w*(p*(1/2))*(u-v)+w*(u*q))^2 ≤
      2*b^2*(w^2*(p^2+q^2)) := by
  have hh : (u-v)^2 ≤ b^2 := sq_le_sq' (by linarith [hu.1,hv.2]) (by linarith [hu.2,hv.1])
  have hg : u^2 ≤ b^2 := pow_le_pow_left₀ hu.1 hu.2 2
  have hi := mul_le_mul_of_nonneg_left hh (sq_nonneg p)
  have hj := mul_le_mul_of_nonneg_left hg (sq_nonneg q)
  have hk : (p*(1/2)*(u-v)+u*q)^2 ≤ 2*b^2*(p^2+q^2) := by
    nlinarith only [hi,hj,sq_nonneg (p*b),sq_nonneg (p*(1/2)*(u-v)-u*q)]
  convert mul_le_mul_of_nonneg_left hk (sq_nonneg w) using 1 <;> ring

theorem exp_half (a : ℝ) : exp (a*(1/2))^2 = exp a := by
  rw [sq,← exp_add]
  ring_nf

theorem log_energy (hs : LogLine u s f) (hr : LogLine v r g)
    (hu : ∀ x, exp (u x) ≤ 1) (hv : ∀ x, exp (v x) ≤ b)
    (hp : ∀ x, 0 ≤ E x) (hi : Integrable E)
    (hd : ∀ᵐ x ∂volume.restrict (box (K+2)),
      2*b^2*(s x*(f x^2+g x^2)) ≤ E x) :
    Energy K (fun x => exp (v x)) (fun x => exp (u x)) E := by
  simp_rw [← exp_half (u _)]
  have hh : ∀ a b, AbsolutelyContinuousOnInterval (fun x => exp (v x)) a b := by
    intro a b
    simpa only [mul_one] using hr.ac_exp 1 a b
  refine anchor_energy (hs.ac_exp (1/2)) hh
    (continuous_exp.comp (hs.cont.mul continuous_const)) (fun x => ?_) hp hi ?_
  · rw [exp_half]
    exact ⟨exp_pos _,hu x⟩
  intro y
  filter_upwards [hd,ae_restrict_of_ae hs.diff,ae_restrict_of_ae hr.diff,ae_restrict_of_ae hs.eq]
    with x hx h1 h2 h3
  erw [(((h1.mul_const (1/2)).exp).mul (h2.exp.sub_const (exp (v y)))).deriv]
  refine (anchor_square ⟨(exp_pos _).le,hv x⟩ ⟨(exp_pos _).le,hv y⟩).trans ?_
  rwa [exp_half,h3]


end Chain

end
end LSV.Calibration.CIR
