/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidual
import Mathlib.Tactic

/-! A calibrated dual remainder under a general centered growth modulus. -/

open Metric Set
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- An approximate preconditioner encloses the nonlinear calibration root,
and a bound on the derivative of the signed dual defect controls the
calibrated price at the certified root radius. -/
theorem exists_preconditioned_shock_with_dual_modulus
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : E → F) (DQ : E → E →L[ℝ] F) (P : E → ℝ) (DP : E → E →L[ℝ] ℝ)
    (B : F ≃L[ℝ] E) (l : F →L[ℝ] ℝ) (ω : ℝ → ℝ) (hω : Monotone ω)
    {r : ℝ} (hr : 0 ≤ r) {q : ℝ≥0} (hq : q < 1)
    (hQ : ∀ x ∈ closedBall (0:E) r, HasFDerivAt Q (DQ x) x)
    (hP : ∀ x ∈ closedBall (0:E) r, HasFDerivAt P (DP x) x)
    (hNeumann : ∀ x ∈ closedBall (0:E) r,
      ‖ContinuousLinearMap.id ℝ E-B.toContinuousLinearMap.comp (DQ x)‖ ≤ q)
    (hMod : ∀ x ∈ closedBall (0:E) r, ‖DP x-l.comp (DQ x)‖ ≤ ω ‖x‖)
    (d : F) (hd : ‖B d‖ ≤ (1-(q:ℝ))*r) :
    let rStar := ‖B d‖/(1-(q:ℝ))
    ∃ x ∈ closedBall (0:E) r, Q x-Q 0 = d ∧ ‖x‖ ≤ rStar ∧
      (∀ z ∈ closedBall (0:E) r, Q z-Q 0 = d → z = x) ∧
      |P x-P 0-l d| ≤ rStar*ω rStar := by
  intro rStar
  let G := fun x => Q x-Q 0-d
  have hDer (x : E) (hx : x ∈ closedBall (0:E) r) :
      HasFDerivWithinAt G (DQ x) (closedBall (0:E) r) x :=
    (((hQ x hx).sub_const (Q 0)).sub_const d).hasFDerivWithinAt
  have hres : ‖B (G 0)‖ ≤ (1-(q:ℝ))*r := by simpa [G] using hd
  obtain ⟨x,hx,hxG,hxErr⟩ := exists_zero_of_preconditioned_residual G DQ B 0 hr hq hDer hNeumann hres
  have hqd : Q x-Q 0 = d := sub_eq_zero.mp hxG
  have hxNorm : ‖x‖ ≤ rStar := by
    simpa [G,rStar] using hxErr 0 (mem_closedBall_self hr)
  have hQR : (q:ℝ) < 1 := by exact_mod_cast hq
  have hR : rStar ≤ r := (div_le_iff₀ (sub_pos.mpr hQR)).2 (by simpa only [mul_comm r] using hd)
  have hUnique (z : E) (hz : z ∈ closedBall (0:E) r) (hzQ : Q z-Q 0 = d) : z = x := by
    have hg : G z = 0 := sub_eq_zero.mpr hzQ
    have hh := hxErr z hz
    rw [hg,map_zero,norm_zero,zero_div] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  let V := fun x => P x-l (Q x)
  let DV := fun x => DP x-l.comp (DQ x)
  let S := closedBall (0:E) rStar
  have hS : S ⊆ closedBall (0:E) r := closedBall_subset_closedBall hR
  have hVD (z : E) (hz : z ∈ S) : HasFDerivWithinAt V (DV z) S z :=
    ((hP z (hS hz)).sub ((l.hasFDerivAt).comp z (hQ z (hS hz)))).hasFDerivWithinAt
  have hVD₀ (z : E) (hz : z ∈ S) : ‖DV z‖ ≤ ω rStar :=
    (hMod z (hS hz)).trans (hω (mem_closedBall_zero_iff.mp hz))
  have hz0 : (0:E) ∈ S := mem_closedBall_self ((norm_nonneg x).trans hxNorm)
  have hzx : x ∈ S := mem_closedBall_zero_iff.mpr hxNorm
  have hBound := (convex_closedBall (0:E) rStar).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hVD hVD₀ hz0 hzx
  have hEq : V x-V 0 = P x-P 0-l d := by
    dsimp only [V]
    rw [← hqd,map_sub]
    ring
  refine ⟨x,hx,hqd,hxNorm,hUnique,?_⟩
  rw [← hEq,← Real.norm_eq_abs]
  rw [sub_zero] at hBound
  have hωpos : 0 ≤ ω rStar := (norm_nonneg _).trans (hVD₀ 0 hz0)
  rw [mul_comm]
  exact hBound.trans (mul_le_mul_of_nonneg_left hxNorm hωpos)

/-- Linewise derivative budgets yield the dual-weighted price modulus
with the absolute quote risk in each component. -/
theorem norm_dual_defect_le_of_row_moduli
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (D₀ D : E →L[ℝ] ℝ) (J₀ J : ι → E →L[ℝ] ℝ)
    (l K : ι → ℝ) {Kp m : ℝ}
    (hCancel : D₀ = ∑ i ∈ I, l i • J₀ i)
    (hPay : ‖D-D₀‖ ≤ Kp*m) (hRow : ∀ i ∈ I, ‖J i-J₀ i‖ ≤ K i*m) :
    ‖D-(∑ i ∈ I, l i • J i)‖ ≤ (Kp+∑ i ∈ I, |l i| * K i)*m := by
  have he : D-(∑ i ∈ I, l i • J i) = (D-D₀)-(∑ i ∈ I, l i • (J i-J₀ i)) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← hCancel]
    abel
  rw [he,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add hPay ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hRow i hi) (abs_nonneg _)

end DufetelleMath.Analysis
