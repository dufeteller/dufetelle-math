/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainWindow

/-!
# Uniform weighted square bound for commuted tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {A : ℝ → ℝ → ℝ} {C : ℝ} {s E : ℝ → ℝ}

variable (H : Ratio a b f g h) (V : Mult a b K L A) (W : Energy K h s E)


def cost (K L C : ℝ) (E : ℝ → ℝ) :=
  2*(2*C*L)^2 * ((line K).real univ + 8*(∫ z, E z))

theorem in_box (K : ℝ) : ∀ᵐ x ∂line K, x ∈ box K := ae_restrict_mem measurableSet_Icc

include H V in
theorem slope_cont (hd : 0 < δ) : Continuous (slope A δ f g) :=
  spread_cont (scalarScaledBump_smooth δ).deriv' (bump_compact hd).deriv (H.integrable V hd)

include H V W

theorem pointwise (hd : 0 < δ) (hd' : δ ≤ 1) (hx : x ∈ box K)
    (hC : 0 < C) (hc : ∀ z, |deriv (scalarScaledBump δ) z| ≤ C/δ^2) :
    s x * slope A δ f g x^2 ≤ 2*(2*C*L)^2 * (1+2*near E δ x/δ) := by
  let r := near E δ x
  have hw := (W.sp x hx).1
  have hu (z : ℝ) (hz : |z-x| ≤ 2*δ) : |h z-h x| ≤ √(2*δ*r/s x) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hw,mul_comm]
    exact W.inc x hx δ ⟨hd,hd'⟩ z hz
  have hL := V.pos
  apply slope_square (W.sp x hx) (near_nonneg W.ep δ x) hd (by positivity)
  have he := derivative_bound (x := x) hd (H.integrable V hd)
    (fun y hy => H.osc V hd hy hu) hc
  exact he.trans_eq (by unfold r; ring)

theorem weighted (hd : 0 < δ) (hd' : δ ≤ 1)
    (hC : 0 < C) (hc : ∀ z, |deriv (scalarScaledBump δ) z| ≤ C/δ^2) :
    Integrable (fun x => s x * slope A δ f g x^2) (line K) ∧
    (∫ x, s x * slope A δ f g x^2 ∂line K) ≤ cost K L C E := by
  have hi : Integrable (fun x => s x * slope A δ f g x^2) (line K) :=
    (W.sc.mul (((slope_cont H V hd).pow 2).continuousOn)).integrableOn_compact isCompact_Icc
  obtain ⟨hj,hh⟩ := near_total K hd W.ep W.ei
  have hv := ((integrable_const (μ := line K) (1:ℝ)).add
    ((hj.const_mul 2).div_const δ)).const_mul (2*(2*C*L)^2)
  refine ⟨hi,(integral_mono_ae hi hv ((in_box K).mono fun x hx =>
    pointwise H V W hd hd' hx hC hc)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (integrable_const _) ((hj.const_mul 2).div_const δ),
    integral_const,smul_eq_mul,mul_one,integral_div,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  rw [div_le_iff₀ hd]
  linarith

theorem unweighted (hK : 0 < K) (hC : 0 < C)
    (hc : ∀ δ > (0:ℝ), ∀ z, |deriv (scalarScaledBump δ) z| ≤ C/δ^2) :
    ∃ B > (0:ℝ), ∀ n : ℕ, MemLp (slope A (radius n) f g) 2 (line K) ∧
      (∫ x, slope A (radius n) f g x^2 ∂line K) ≤ B := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) W.sc
  refine ⟨max 1 (cost K L C E / s x),one_pos.trans_le (le_max_left _ _),fun n => ?_⟩
  have hd := radius_pos n
  have hw := slope_cont H V hd
  have hi : Integrable (fun y => slope A (radius n) f g y^2) (line K) :=
    (hw.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨(memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr hi,
    le_max_of_le_right ((le_div_iff₀ (W.sp x hx).1).mpr ?_)⟩
  rw [mul_comm,← integral_const_mul]
  obtain ⟨hj,he⟩ := weighted H V W hd (radius_le n) hC (hc _ hd)
  exact (integral_mono_ae (hi.const_mul _) hj ((in_box K).mono fun y hy =>
    mul_le_mul_of_nonneg_right (hm hy) (sq_nonneg _))).trans he

end Chain

end
end LSV.Calibration.CIR
