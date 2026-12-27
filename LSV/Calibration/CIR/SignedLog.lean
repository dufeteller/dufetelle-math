/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedMean
import LSV.Calibration.CIR.SignedLimit

/-!
# The rank logarithms stay in a fixed ball of the weighted square space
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

open V5.Parabolic (Field)


def rankLog (n : ℕ) (z : ℝ × ℝ) := log (F.rankMean n z)

theorem rankLog_budget (hw : F.U.mode = .plain) :
    ∃ B > (0:ℝ), ∀ n : ℕ, MemLp (F.rankLog n) 2 F.paid ∧
      (∫ z, F.rankLog n z^2 ∂F.paid) ≤ B := by
  let R := 4*(D.T^F.m*(∫ _ in Ioc (0:ℝ) D.T, F.K)+F.K/P.ν^2)
  refine ⟨|R|+1,by positivity,fun n => ?_⟩
  let G := fun z => z.1^F.m * F.rankLog n z^2
  have hm : Measurable (F.rankLog n) := (F.rankMean_meas n).log
  have mg : Measurable G := (measurable_fst.pow_const F.m).mul (hm.pow_const 2)
  obtain ⟨hi,hb⟩ := F.rankMean_budget n
  obtain ⟨hj,hc⟩ := F.rankCost_budget n hw
  have hi' := hi.const_mul (D.T^F.m)
  have hj' := hj.div_const (P.ν^2)
  let H := fun z => 4*(D.T^F.m*F.rankMean n z + F.rankCost n z/P.ν^2)
  have hh : Integrable H F.prices := (hi'.add hj').const_mul 4
  have he : ∀ᵐ z ∂F.prices, ‖G z‖ ≤ H z := by
    filter_upwards [F.price_dates] with z hz
    let t : D.Time := ⟨z.1,hz⟩
    let w := F.input n t z.2
    have hl := (F.A n).log_cost w F.B F.polynomial hw
    have hu : z.1^F.m*(F.A n).I w F.B ≤ F.sectionCost n t z.2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ((F.A n).X_nonneg w))
        (pow_nonneg hz.1.le F.m)).trans (F.controls_Fisher n t _)
    have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.1.le hz.2 F.m)
      ((F.A n).M_pos w).le
    have hd := div_le_div_of_nonneg_right hu (sq_nonneg P.ν)
    simp only [G,H,rankLog,rankMean,rankCost,Market.date,dite_eq_left hz]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.1.le _) (sq_nonneg _))]
    change z.1^F.m * log ((F.A n).M w)^2 ≤
      4*(D.T^F.m*(F.A n).M w + F.sectionCost n t z.2/P.ν^2)
    have h := mul_le_mul_of_nonneg_left hl (pow_nonneg hz.1.le F.m)
    change _ ≤ z.1^F.m*(4*((F.A n).M w+(F.A n).I w F.B/P.ν^2)) at h
    rw [mul_left_comm,mul_add (z.1^F.m),← mul_div_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hv hd) (by norm_num))
  have hg := hh.mono' mg.aestronglyMeasurable he
  have hf := F.paid_transfer (fun z => F.rankLog n z^2)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hf.1.mpr hg),?_⟩
  have hle : (∫ z, G z ∂F.prices) ≤ ∫ z, H z ∂F.prices :=
    integral_mono_ae hg hh (he.mono fun z hz => (le_abs_self _).trans hz)
  refine hf.2.le.trans (hle.trans (le_trans ?_ ((le_abs_self R).trans (by linarith))))
  unfold H R
  rw [integral_const_mul,integral_add hi' hj',integral_const_mul,integral_div]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hb (pow_nonneg D.pos.le _))
    (div_le_div_of_nonneg_right hc (sq_nonneg _))) (by norm_num)
end Sequence

end
end LSV.Calibration.CIR
