/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.SpatialFreezing

/-!
# Bounded mean oscillation of the gradient uniformly in the resolution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {m M L B r : ℝ} {U : Flow} {A : Field} {z : Pt}

theorem improvement (hm : 0 < m) (M L : ℝ) :
    ∃ q C : ℝ, 0 < q ∧ q ≤ 1/2 ∧ 0 < C ∧
      ∀ {B : ℝ} {U : Flow} {A : Field}, Controlled m M L B U A →
      ∀ z ∈ cylinder (1/4), ∀ r ∈ Ioc (0:ℝ) (1/4), ∀ b : ℝ, ∃ b' : ℝ,
      localCost z (r*q) (centered b' U.g) ≤
        (1/2)*q^3*localCost z r (centered b U.g) + C*r^3*B^2 := by
  obtain ⟨q,C,hq,hq',hC,h⟩ := oscillation_step hm M (by norm_num : (0:ℝ) < 1/2)
  have hc := coarse_pos hm M
  refine ⟨q,C*(4+2*L^2*coarse m M),hq,hq',by positivity,?_⟩
  intro B U A H z hz r hr b
  obtain ⟨a,ha,ha',he⟩ := H.freeze hz hr.1 hr.2
  have hp : r ≤ 1/2 := by linarith [hr.2]
  obtain ⟨c,hc⟩ := h (U.zoomed hz hr.1 hp) a ha ha' b
  refine ⟨c,?_⟩
  have hg (b : ℝ) : Continuous (centered b U.g) := U.cg.sub continuous_const
  have hw (b : ℝ) : centered b U.g ∘ zoom z r = centered b (U.zoomed hz hr.1 hp).g := by
    rw [U.zoomed_g]
    rfl
  rw [zoom_cost z hr.1 hq (hg c),unit_cost z hr.1 (hg b),hw,hw]
  have hu := hc.trans (add_le_add_right (mul_le_mul_of_nonneg_left he hC.le) _)
  exact (mul_le_mul_of_nonneg_left hu (pow_nonneg hr.1.le 3)).trans_eq (by ring)

/-- Uniform quadratic BMO on every backwards cylinder within the interior.
Both the bound and the fixed starting radius are independent of the
pointwise norm of the derivative. -/
theorem bmo (hm : 0 < m) (M L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℝ} {U : Flow} {A : Field}, Controlled m M L B U A →
      ∀ z ∈ cylinder (1/4), ∀ r ∈ Ioc (0:ℝ) (1/4), ∃ b : ℝ,
        localCost z r (centered b U.g) ≤ K * r^3 * B^2 := by
  obtain ⟨q,C,hq,hq',hC,h⟩ := improvement hm M L
  let K := max (coarse m M / (q/4)^2) (2*C/q^3)
  have hc := coarse_pos hm M
  have hk : 0 < K := by unfold K; positivity
  have h₀ : coarse m M ≤ K*(q/4)^2 := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have h₁ : 2*C ≤ K*q^3 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  refine ⟨K,hk,?_⟩
  intro B U A H z hz r hr
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr.1 (by linarith : q < 1)
  induction n generalizing r with
  | zero => rw [pow_zero] at hn; linarith [hr.2]
  | succ n ih =>
    by_cases hsmall : r ≤ q/4
    · let R := r/q
      have hp : R ∈ Ioc (0:ℝ) (1/4) :=
        ⟨div_pos hr.1 hq,(div_le_iff₀ hq).mpr (by linarith)⟩
      have he : R*q = r := div_mul_cancel₀ _ hq.ne'
      obtain ⟨b,hb⟩ := ih R hp ((lt_div_iff₀ hq).mpr (by rwa [← pow_succ]))
      obtain ⟨b',hb'⟩ := h H z hz R hp b
      refine ⟨b',?_⟩
      rw [← he]
      refine (hb'.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ (1/2:ℝ)*q^3)) _)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (pow_nonneg hp.1.le 3) (sq_nonneg B))]
    · refine ⟨0,?_⟩
      rw [show centered 0 U.g = U.g by funext w; simp [centered]]
      have hh := h₀.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ q/4) (le_of_not_ge hsmall) 2) hk.le)
      exact (H.local_energy hz hr.1 hr.2).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hr.1.le) (sq_nonneg B)).trans_eq (by ring))

end
end LSV.Calibration.V5.Parabolic
