/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CenteredEquation

/-!
# Determination of signed integrable functions by squared tensor tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

open Tensor (Regular)
variable {η ψ u : ℝ → ℝ} {a b : ℝ}


variable {β : Measure Site} {g : Site → ℝ}

theorem rectangles (hi : Integrable g β) (h : ∀ a b c d : ℚ,
    (∫ z in Ioo (a:ℝ) b ×ˢ Ioo (c:ℝ) d, g z ∂β) = 0) : g =ᵐ[β] 0 := by
  let p := fun z => max (g z) 0
  let q := fun z => max (-g z) 0
  have hp : Integrable p β := hi.pos_part
  have hq : Integrable q β := hi.neg.pos_part
  have np (z) : 0 ≤ p z := le_max_right _ _
  have nq (z) : 0 ≤ q z := le_max_right _ _
  have he (z) : p z - q z = g z := by
    unfold p q
    rcases le_total (g z) 0 with hz | hz
    · rw [max_eq_right hz,max_eq_left (neg_nonneg.mpr hz),zero_sub,neg_neg]
    rw [max_eq_left hz,max_eq_right (neg_nonpos.mpr hz),sub_zero]
  have hi' : (∫⁻ z, ENNReal.ofReal (p z) ∂β) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ np)]
    exact ENNReal.ofReal_ne_top
  let := isFiniteMeasure_withDensity hi'
  have h₀ : (fun z => ENNReal.ofReal (p z)) =ᵐ[β] fun z => ENNReal.ofReal (q z) := by
    refine (withDensity_eq_iff hp.aemeasurable.ennreal_ofReal hq.aemeasurable.ennreal_ofReal
      hi').mp (Rigidity.rectangle_ext ?_)
    intro a b c d
    have hm := measurableSet_Ioo (a := (a:ℝ)) (b := (b:ℝ)) |>.prod
      (measurableSet_Ioo (a := (c:ℝ)) (b := (d:ℝ)))
    rw [withDensity_apply _ hm,withDensity_apply _ hm,
      ← ofReal_integral_eq_lintegral_ofReal hp.integrableOn (ae_of_all _ np),
      ← ofReal_integral_eq_lintegral_ofReal hq.integrableOn (ae_of_all _ nq)]
    congr 1
    apply sub_eq_zero.mp
    rw [← integral_sub hp.integrableOn hq.integrableOn]
    simp_rw [he,h]
  filter_upwards [h₀] with z hz
  exact (he z).symm.trans (sub_eq_zero.mpr ((ENNReal.ofReal_eq_ofReal_iff (np z) (nq z)).mp hz))

def mask (a b : ℝ) (n : ℕ) (x : ℝ) :=
  smoothTransition ((x-a)*(n:ℝ)-1) * smoothTransition ((b-x)*(n:ℝ)-1)

theorem mask_smooth (a b : ℝ) (n : ℕ) : ContDiff ℝ ∞ (mask a b n) := by
  unfold mask
  exact (smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : ℝ => (x-a)*(n:ℝ)-1))).mul
    (smoothTransition.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ (fun x : ℝ => (b-x)*(n:ℝ)-1)))

theorem mask_range (a b : ℝ) (n : ℕ) (x : ℝ) : mask a b n x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

theorem mask_eventually (hx : x ∈ Ioo a b) :
    ∀ᶠ n in atTop, mask a b n x = 1 := by
  have hp := sub_pos.mpr hx.1
  have hq := sub_pos.mpr hx.2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/(x-a))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/(b-x)))] with n h₁ h₂
  have hl := (div_le_iff₀ hp).mp h₁
  have hr := (div_le_iff₀ hq).mp h₂
  rw [mask,smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith),mul_one]

theorem mask_outside (hx : x ∉ Ioo a b) (n : ℕ) : mask a b n x = 0 := by
  by_cases h : a < x
  · have hb : b ≤ x := le_of_not_gt fun h' => hx ⟨h,h'⟩
    rw [mask,smoothTransition.zero_of_nonpos (show (b-x)*(n:ℝ)-1 ≤ 0 from
      sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb)
        (by positivity)).trans zero_le_one)),mul_zero]
  rw [mask,smoothTransition.zero_of_nonpos (show (x-a)*(n:ℝ)-1 ≤ 0 from
    sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h))
      (by positivity)).trans zero_le_one)),zero_mul]


end Compensation

end
end LSV.Calibration.CIR
