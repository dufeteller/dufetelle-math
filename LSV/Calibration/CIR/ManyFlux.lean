/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyCost

/-!
# Weak convergence of spatial derivatives against each density flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {f : ι → ℝ → ℝ} {g u v : ℝ → ℝ} {h : ℝ → ι → ℝ}
  {A : ℝ → (ι → ℝ) → ℝ} {C : ℝ} {s E : ℝ → ℝ}

variable (H : Ratios a b f g h) (V : Mult a b K L A) (W : Energy K h s E)

include H V in
theorem slope_outside (hd : 0 < δ) (hd' : δ ≤ 1) (hx : x ∉ box K) :
    slope A δ f g x = 0 := by
  unfold slope spread
  rw [← MeasureTheory.integral_zero (μ := (volume : Measure ℝ)) (G := ℝ)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  by_cases hy : K < |y|
  · rw [weight,V.zero y hy _ (H.inside hd y),mul_zero]
  have hw : δ < |x-y| := by
    have hu := abs_sub_abs_le_abs_sub x y
    have hx' : K+1 < |x| := lt_of_not_ge (mt abs_le.mp hx)
    linarith
  rw [dx_zero hd hw,zero_mul]

include W in
theorem flux_square (hu : Measurable u) (hi : Integrable (fun x => u x^2/s x) (line K)) :
    MemLp u 2 (line K) := by
  apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
  apply hi.mono_nonneg (hu.pow_const _).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
  filter_upwards [in_box K] with x hx
  obtain ⟨hp,hle⟩ := W.sp x hx
  rw [le_div_iff₀ hp]
  exact mul_le_of_le_one_right (sq_nonneg _) hle

include H V W

theorem flux_limit (hK : 0 < K) (hu : Measurable u)
    (hi : Integrable (fun x => u x^2/s x) (line K)) :
    Tendsto (fun n => ∫ x, slope A (radius n) f g x*u x) atTop
      (𝓝 (∫ x, deriv (fun z => A z (h z)) x*u x ∂line K)) := by
  obtain ⟨C,hC,hc⟩ := dx_bound
  obtain ⟨B,hB,hb⟩ := unweighted H V W hK hC hc
  apply (weak_slopes (a := -(K+1)) (b := K+1) (by linarith) hB
    (F := fun n => approx A (radius n) f g) (f := fun z => A z (h z))
    (fun x _ => H.approx_limit V x) hb (fun n x _ =>
      spread_dx (scalarScaledBump_smooth _) (bump_compact (radius_pos n))
        (H.integrable V (radius_pos n)) _) (flux_square W hu hi)).congr'
  exact Eventually.of_forall fun n => setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [slope_outside H V (radius_pos n) (radius_le n) hx,zero_mul])

theorem flux_bound (hd : 0 < δ) (hd' : δ ≤ 1)
    (hC : 0 < C) (hc : ∀ z, |deriv (scalarScaledBump δ) z| ≤ C/δ^2)
    (hu : Measurable u) (hi : Integrable (fun x => u x^2/s x) (line K)) :
    ‖∫ x, slope A δ f g x*u x‖ ≤ cost K L C E + ∫ x, u x^2/s x ∂line K := by
  obtain ⟨hj,hh⟩ := weighted H V W hd hd' hC hc
  have hw := slope_cont H V hd
  have hm := (memLp_two_iff_integrable_sq (hw.aestronglyMeasurable (μ := line K))).mpr
    ((hw.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hl := hm.integrable_mul (flux_square W hu hi)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box K)
    (fun x hx => by rw [slope_outside H V hd hd' hx,zero_mul])]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_ae hl.norm (hj.add hi) ?_).trans ?_
  · filter_upwards [in_box K] with x hx
    have hp := (W.sp x hx).1
    let r := slope A δ f g x
    change ‖r*u x‖ ≤ s x*r^2 + u x^2/s x
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · rw [neg_le,← sub_le_iff_le_add',le_div_iff₀ hp]
      nlinarith [sq_nonneg (s x*r+u x),sq_nonneg (s x*r),sq_nonneg (u x)]
    rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    nlinarith [sq_nonneg (s x*r-u x),sq_nonneg (s x*r),sq_nonneg (u x)]
  simp only [Pi.add_apply]
  rw [integral_add hj hi]
  exact add_le_add_left hh _


end Chain.Many
end
end LSV.Calibration.CIR
