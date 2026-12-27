/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.ExponentBudget
import LSV.PositiveFactor.Scaffold.CommonLaw

/-! M5 for the TARGET diffusion, with no approximating inverse variance.
The two target weights are s²/y and s²*y. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- P2 gives an envelope for either y^(±β) s^(-2β).
For small y the worst inverse exponent is β, independently of lam. -/
theorem positive_target_weight_envelope (c lam β s y e : ℝ)
    (hc : 0 < c) (hLam : 0 ≤ lam) (hβ : 0 < β) (hy : 0 < y)
    (hs : c/(1+y)^lam ≤ s) (he₁ : -β ≤ e) (he₂ : e ≤ β) :
    s^(-2*β)*y^e ≤ (c/(2:ℝ)^lam)^(-2*β)*
      (y^(-β)+y^((1+2*lam)*β)) := by
  let k := c/(2:ℝ)^lam
  have hk : 0 < k := by dsimp [k]; positivity
  have hs0 : 0 < s := (by positivity : 0 < c/(1+y)^lam).trans_le hs
  by_cases h : y ≤ 1
  · have hs' : k ≤ s := by
      apply le_trans _ hs
      exact div_le_div_of_nonneg_left hc.le (by positivity)
        (Real.rpow_le_rpow (by positivity : 0 ≤ 1+y) (by linarith : 1+y ≤ 2) hLam)
    have hp : s^(-2*β) ≤ k^(-2*β) :=
      Real.rpow_le_rpow_of_nonpos hk hs' (by linarith)
    have hy' : y^e ≤ y^(-β) := Real.rpow_le_rpow_of_exponent_ge hy h he₁
    calc
      _ ≤ k^(-2*β)*y^(-β) := mul_le_mul hp hy' (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hk.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg hk.le _)
  · have hy1 : 1 ≤ y := (lt_of_not_ge h).le
    have hb : (1+y)^lam ≤ (2:ℝ)^lam*y^lam := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hLam
    have hs' : k/y^lam ≤ s := by
      dsimp [k]
      rw [div_div]
      exact (div_le_div_of_nonneg_left hc.le (by positivity) hb).trans hs
    have hpow : s^(-2*β) ≤ k^(-2*β)*y^(2*lam*β) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < k/y^lam) hs' (by linarith : -2*β ≤ 0)).trans_eq ?_
      rw [Real.div_rpow hk.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le,
        div_eq_mul_inv, ← Real.rpow_neg hy.le]
      rw [show -(lam*(-2*β)) = 2*lam*β by ring]
    have he : 2*lam*β+e ≤ (1+2*lam)*β := by linarith
    calc
      _ ≤ (k^(-2*β)*y^(2*lam*β))*y^e := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hy.le _)
      _ = k^(-2*β)*y^(2*lam*β+e) := by rw [mul_assoc, ← Real.rpow_add hy]
      _ ≤ k^(-2*β)*y^((1+2*lam)*β) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1 he) (Real.rpow_nonneg hk.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg hk.le _)

/-- The two weights for the logarithmic and physical derivative use the
same power envelope. The physical weight is (J eta)^2, not eta_n² J². -/
theorem positive_target_weights (c lam β s z : ℝ)
    (hc : 0 < c) (hLam : 0 ≤ lam) (hβ : 0 < β)
    (hs : c/(1+Real.exp z)^lam ≤ s) :
    let M := (c/(2:ℝ)^lam)^(-2*β)*
      (Real.exp (-β*z)+Real.exp (((1+2*lam)*β)*z))
    (s^2/Real.exp z)^(-β) ≤ M ∧ (s^2*Real.exp z)^(-β) ≤ M := by
  intro M
  have hs0 : 0 < s := (by positivity : 0 < c/(1+Real.exp z)^lam).trans_le hs
  have hpow : (s^2)^(-β) = s^(-2*β) := by
    rw [show -2*β = (2:ℝ)*(-β) by ring, Real.rpow_mul hs0.le, Real.rpow_two]
  have he (u : ℝ) : (Real.exp z)^u = Real.exp (u*z) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have h₁ := positive_target_weight_envelope c lam β s (Real.exp z) β hc hLam hβ
    (Real.exp_pos _) hs (by linarith) le_rfl
  have h₂ := positive_target_weight_envelope c lam β s (Real.exp z) (-β) hc hLam hβ
    (Real.exp_pos _) hs le_rfl (by linarith)
  constructor
  · rw [Real.div_rpow (sq_nonneg _) (Real.exp_pos _).le, hpow, div_eq_mul_inv,
      ← Real.rpow_neg (Real.exp_pos z).le, neg_neg]
    simpa only [he,M] using h₁
  · rw [Real.mul_rpow (sq_nonneg _) (Real.exp_pos _).le,hpow]
    simpa only [he,M] using h₂

/-- Integrate both target weights with only the inverse β and one positive
moment. The assumption P2 may hold a.e. on the cylinder. -/
theorem positive_target_weight_integrability (κ : Measure ℝ)
    (p S : PositiveSpaceTime → ℝ) (hp : Measurable p) (hS : Measurable S)
    (hp0 : 0 ≤ p) (c lam β : ℝ) (hc : 0 < c) (hLam : 0 ≤ lam) (hβ : 0 < β)
    (hSl : ∀ᵐ w ∂κ.prod volume, c/(1+Real.exp w.2.2)^lam ≤ S w)
    (hneg : Integrable (fun w => Real.exp (-β*w.2.2)*p w) (κ.prod volume))
    (hpos : Integrable (fun w => Real.exp (((1+2*lam)*β)*w.2.2)*p w) (κ.prod volume)) :
    Integrable (fun w => p w*(S w^2/Real.exp w.2.2)^(-β)) (κ.prod volume) ∧
    Integrable (fun w => p w*(S w^2*Real.exp w.2.2)^(-β)) (κ.prod volume) := by
  let K := (c/(2:ℝ)^lam)^(-2*β)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE := (hneg.add hpos).const_mul K
  constructor
  · apply hE.mono'
    · exact (hp.mul (((hS.pow_const (2 : ℕ)).div (by fun_prop : Measurable (fun w : PositiveSpaceTime => Real.exp w.2.2))).pow_const (-β))).aestronglyMeasurable
    · filter_upwards [hSl] with w hw
      have hb := (positive_target_weights c lam β (S w) w.2.2 hc hLam hβ hw).1
      rw [Real.norm_of_nonneg (mul_nonneg (hp0 w) (Real.rpow_nonneg (by positivity) _))]
      calc
        _ ≤ p w*(K*(Real.exp (-β*w.2.2)+Real.exp (((1+2*lam)*β)*w.2.2))) :=
          mul_le_mul_of_nonneg_left hb (hp0 w)
        _ = _ := by dsimp [K]; ring
  · apply hE.mono'
    · exact (hp.mul (((hS.pow_const (2 : ℕ)).mul (by fun_prop : Measurable (fun w : PositiveSpaceTime => Real.exp w.2.2))).pow_const (-β))).aestronglyMeasurable
    · filter_upwards [hSl] with w hw
      have hb := (positive_target_weights c lam β (S w) w.2.2 hc hLam hβ hw).2
      rw [Real.norm_of_nonneg (mul_nonneg (hp0 w) (Real.rpow_nonneg (by positivity) _))]
      calc
        _ ≤ p w*(K*(Real.exp (-β*w.2.2)+Real.exp (((1+2*lam)*β)*w.2.2))) :=
          mul_le_mul_of_nonneg_left hb (hp0 w)
        _ = _ := by dsimp [K]; ring

end
end LSV.PositiveFactor.Scaffold
