/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.GradientSplit

/-!
# Improvement of mean-square oscillation with time-measurable diffusion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {m M ε : ℝ}

def loss (B C M : ℝ) :=
  2*B^2*C + 4*4^8*12*B^2*(3+2*M^2)

private theorem loss_bound {B C d E F W H : ℝ}
    (hC : 0 < C) (hd : 0 < d) (hd' : d ≤ 1) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hs : d ≤ ε / loss B C M)
    (hH : H ≤ B^2 * (C * (d^16*E + F))) (hW : W ≤ (1+2*M^2)*E + 2*F) :
    2*(H + 2*(d^5)^3 * (4^8 * (12*B^2*d^2*W))) ≤
      ε * (d^5)^3 * E + loss B C M * F := by
  have he : d^17*W ≤ (3+2*M^2)*(d^16*E+F) := by
    refine (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ d^17)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hd.le hd' (by decide : 16 ≤ 17))
      (show 0 ≤ (1+2*M^2)*E by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le hd' (n := 17)) hF
    linarith only [h₁,h₂,hF,show 0 ≤ M^2*F by positivity,show 0 ≤ d^16*E by positivity]
  have hl : 0 ≤ loss B C M := by unfold loss; positivity
  have hu : d * loss B C M ≤ ε := by
    rcases hl.eq_or_lt with h|h
    · rw [← h,div_zero] at hs
      linarith
    exact (le_div_iff₀ h).mp hs
  have h₁ := mul_le_mul_of_nonneg_right he (show 0 ≤ 4*4^8*12*B^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hu (show 0 ≤ d^15*E by positivity)
  unfold loss at *
  linarith only [hH,h₁,h₂]

/-- At one fixed scale, the mean-square oscillation contracts by any
prescribed factor, up to the L² cost of the divergence source. -/
theorem oscillation_step (hm : 0 < m) (M : ℝ) (hε : 0 < ε) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < C ∧ ∀ (U : Flow) (a : ℝ → ℝ),
      Bdd (frozen a) → (∀ t ∈ time 1, a t ∈ Icc m M) → ∀ b : ℝ, ∃ b' : ℝ,
      mass r (centered b' U.g) ≤ ε*r^3*energy 1 (centered b U.g) +
        C*energy 1 (U.error (frozen a)) := by
  obtain ⟨B,hB,hψ⟩ := kernel_budget
  obtain ⟨e,C,he,hC,H⟩ := high_error hm M 8 (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1) le_rfl
  have hL : 0 < loss B C M := by unfold loss; positivity
  let d := min (1/16:ℝ) (min e (ε / loss B C M))
  have hd : 0 < d := by unfold d; positivity
  have ⟨hd',h₀⟩ := le_min_iff.mp (le_refl d : d ≤ min (1/16) (min e (ε / loss B C M)))
  have ⟨h₁,h₂⟩ := le_min_iff.mp h₀
  refine ⟨d^5,loss B C M,by positivity,
    (pow_le_of_le_one hd.le (by linarith) (by decide : 5 ≠ 0)).trans (by linarith),hL,?_⟩
  intro U a ha hb b
  obtain ⟨c,hc⟩ := U.split ha b hB hψ hd hd'
  refine ⟨c,hc.trans (loss_bound hC hd (by linarith) (energy_nonneg _ _) (energy_nonneg _ _)
    h₂ ?_ (U.work_le hm ha hb b))⟩
  refine mean_energy (U.cg.sub continuous_const) 8 (fun x => (hψ x).1) ?_
  intro s hs
  have h₃ := mul_nonneg hd.le hs.1
  have h₄ := mul_le_of_le_one_right hd.le hs.2
  exact (H (d*s) ⟨h₃,h₄.trans h₁⟩ U b a ha hb).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ h₄ 16) (energy_nonneg _ _)) _) hC.le)

end
end LSV.Calibration.V5.Parabolic
