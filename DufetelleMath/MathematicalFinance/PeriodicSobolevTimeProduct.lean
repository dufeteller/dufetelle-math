/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeContinuousImageGraph
import DufetelleMath.MathematicalFinance.PeriodicUnitSobolevProduct

/-! The continuous and square-integrable norms used for periodic products in time. -/

open Set MeasureTheory

namespace DufetelleMath.MathematicalFinance

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000

private abbrev H := periodicSobolevHn 1 1

/-- Spatial restriction from order `s+2` to order `s+1`. -/
private abbrev lower (s : ℕ) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))

/-- The periodic space `C([0,T]; H^(s+1)) ∩ L²(0,T; H^(s+2))`, with
the two coordinates identified by spatial restriction almost everywhere. -/
abbrev periodicSobolevTimeZ {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :=
  @Analysis.timeContinuousImageGraph (H (s + 2)) (H (s + 1))
    (inferInstanceAs (NormedAddCommGroup (H (s + 2)))) (inferInstanceAs (NormedSpace ℝ (H (s + 2))))
    (inferInstanceAs (NormedAddCommGroup (H (s + 1)))) (inferInstanceAs (NormedSpace ℝ (H (s + 1))))
    T hT (lower s)

/-- This intersection is complete for the product norm. -/
theorem completeSpace_periodicSobolevTimeZ {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :
    CompleteSpace (periodicSobolevTimeZ hT s) := by
  let _ : CompleteSpace (H (s + 1)) := completeSpace_periodicSobolevHn 1 1 (s + 1)
  let _ : CompleteSpace (H (s + 2)) := completeSpace_periodicSobolevHn 1 1 (s + 2)
  exact Analysis.completeSpace_timeContinuousImageGraph hT (lower s)

/-- The sum of the two norms used for the periodic time algebra. -/
def periodicSobolevTimeZSumNorm {T : ℝ} {hT : 0 ≤ T} {s : ℕ}
    (u : periodicSobolevTimeZ hT s) : ℝ :=
  ‖u.val.1‖ + ‖u.val.2‖

theorem norm_le_periodicSobolevTimeZSumNorm {T : ℝ} {hT : 0 ≤ T} {s : ℕ}
    (u : periodicSobolevTimeZ hT s) : ‖u‖ ≤ periodicSobolevTimeZSumNorm u := by
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ ‖u.val.1‖ + ‖u.val.2‖
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem periodicSobolevTimeZSumNorm_le {T : ℝ} {hT : 0 ≤ T} {s : ℕ}
    (u : periodicSobolevTimeZ hT s) : periodicSobolevTimeZSumNorm u ≤ 2 * ‖u‖ := by
  change ‖u.val.1‖ + ‖u.val.2‖ ≤ 2 * ‖u.val‖
  rw [two_mul]
  exact add_le_add (norm_fst_le u.val) (norm_snd_le u.val)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 6000000 in
/-- Pointwise multiplication preserves the periodic time intersection,
with an explicit bound for its sum norm. -/
theorem exists_periodicSobolevTimeZ_product {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (hs : 4 ≤ s)
    (u v : periodicSobolevTimeZ hT s) :
    ∃ z : periodicSobolevTimeZ hT s,
      (∀ t, z.val.1 t = periodicUnitSobolevProduct s hs (u.val.1 t) (v.val.1 t)) ∧
      z.val.2.val =ᵐ[volume.restrict (Ioc 0 T)]
        (fun t => periodicUnitSobolevProduct (s + 1) (by omega) (u.val.2.val t) (v.val.2.val t)) ∧
      periodicSobolevTimeZSumNorm z ≤
        (4 * (2 : ℝ) ^ (s + 2)) * (periodicSobolevTimeZSumNorm u * periodicSobolevTimeZSumNorm v) := by
  let I := ↥(Icc 0 T)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let R := lower s
  let A := periodicUnitSobolevProduct s hs
  let B := periodicUnitSobolevProduct (s + 1) (show 4 ≤ s + 1 by omega)
  let L : C(I,H (s + 1)) := ⟨fun t => A (u.val.1 t) (v.val.1 t), by
    exact (A.continuous.comp u.val.1.continuous).clm_apply v.val.1.continuous⟩
  let C := 4 * (2 : ℝ) ^ (s + 2)
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  have rep (w : periodicSobolevTimeZ hT s) :
      (fun t => w.val.1 (Analysis.clampTimeInterval hT t)) =ᵐ[μ] fun t => R (w.val.2.val t) :=
    (Analysis.mem_timeContinuousImageGraph_iff hT R _ _).mp w.prop
  have bound (w : periodicSobolevTimeZ hT s) : ∀ᵐ t ∂μ, ‖R (w.val.2.val t)‖ ≤ ‖w.val.1‖ :=
    (rep w).mono fun t ht => by
      change w.val.1 (Analysis.clampTimeInterval hT t) = R (w.val.2.val t) at ht
      rw [← ht]
      exact ContinuousMap.norm_coe_le_norm _ _
  obtain ⟨P, eP, nP⟩ := exists_periodicUnitSobolevProduct_memLp_two (s + 1)
    (by omega) u.val.2 v.val.2 (norm_nonneg u.val.1) (norm_nonneg v.val.1) (bound u) (bound v)
  have compAE : (fun t => L (Analysis.clampTimeInterval hT t)) =ᵐ[μ] fun t => R (P.val t) := by
    filter_upwards [rep u, rep v, eP] with t hu hv hP
    change u.val.1 (Analysis.clampTimeInterval hT t) = R (u.val.2.val t) at hu
    change v.val.1 (Analysis.clampTimeInterval hT t) = R (v.val.2.val t) at hv
    change P.val t = B (u.val.2.val t) (v.val.2.val t) at hP
    change A (u.val.1 (Analysis.clampTimeInterval hT t)) (v.val.1 (Analysis.clampTimeInterval hT t)) =
      R (P.val t)
    have h := periodicUnitSobolevProduct_restrict_succ s hs (u.val.2.val t) (v.val.2.val t)
    exact (congrArg₂ (fun x y : H (s + 1) => A x y) hu hv).trans
      (h.symm.trans (congrArg (fun w : H (s + 2) => R w) hP.symm))
  have compat : (L,P) ∈ periodicSobolevTimeZ hT s :=
    (Analysis.mem_timeContinuousImageGraph_iff hT R L P).mpr compAE
  have nL : ‖L‖ ≤ C * (‖u.val.1‖ * ‖v.val.1‖) := by
    apply (ContinuousMap.norm_le L (by positivity)).mpr
    intro t
    let x := u.val.1 t
    let y := v.val.1 t
    have H := norm_periodicUnitSobolevProduct_le s hs x y
    have ntX : ‖x‖ ≤ ‖u.val.1‖ := ContinuousMap.norm_coe_le_norm _ _
    have ntY : ‖y‖ ≤ ‖v.val.1‖ := ContinuousMap.norm_coe_le_norm _ _
    let Q := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
    have hX : ‖Q x‖ ≤ ‖u.val.1‖ := (norm_periodicSobolevHnRestrict_apply_le 1 1 _ x).trans ntX
    have hY : ‖Q y‖ ≤ ‖v.val.1‖ := (norm_periodicSobolevHnRestrict_apply_le 1 1 _ y).trans ntY
    have hx : ‖Q x‖ * ‖y‖ ≤ ‖u.val.1‖ * ‖v.val.1‖ :=
      mul_le_mul hX ntY (norm_nonneg _) (norm_nonneg _)
    have hy : ‖x‖ * ‖Q y‖ ≤ ‖u.val.1‖ * ‖v.val.1‖ :=
      mul_le_mul ntX hY (norm_nonneg _) (norm_nonneg _)
    refine H.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)).trans_eq ?_)
    dsimp only [C]
    have ep : (2 : ℝ) ^ (s + 2) = (2 : ℝ) ^ (s + 1) * 2 := pow_succ _ _
    rw [ep]
    ring
  refine ⟨⟨(L,P),compat⟩,fun _ => rfl,eP,?_⟩
  change ‖L‖ + ‖P‖ ≤ C * ((‖u.val.1‖ + ‖u.val.2‖) * (‖v.val.1‖ + ‖v.val.2‖))
  have pBudget : ‖P‖ ≤ C * (‖u.val.1‖ * ‖v.val.2‖ + ‖v.val.1‖ * ‖u.val.2‖) := nP
  calc
    _ ≤ C * (‖u.val.1‖ * ‖v.val.1‖ + (‖u.val.1‖ * ‖v.val.2‖ + ‖v.val.1‖ * ‖u.val.2‖)) := by
      rw [mul_add]
      exact add_le_add nL pBudget
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      nlinarith only [mul_nonneg (norm_nonneg u.val.2) (norm_nonneg v.val.2)]

/-- The product is determined by its pointwise continuous representative
and the almost-everywhere product in the upper Sobolev space. -/
theorem existsUnique_periodicSobolevTimeZ_product {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (hs : 4 ≤ s)
    (u v : periodicSobolevTimeZ hT s) :
    ∃! z : periodicSobolevTimeZ hT s,
      (∀ t, z.val.1 t = periodicUnitSobolevProduct s hs (u.val.1 t) (v.val.1 t)) ∧
      z.val.2.val =ᵐ[volume.restrict (Ioc 0 T)]
        (fun t => periodicUnitSobolevProduct (s + 1) (by omega) (u.val.2.val t) (v.val.2.val t)) := by
  obtain ⟨z,htrace,hvalue,_⟩ := exists_periodicSobolevTimeZ_product hT s hs u v
  refine ⟨z,⟨htrace,hvalue⟩,fun w hw => ?_⟩
  apply Subtype.ext
  exact Prod.ext (ContinuousMap.ext fun t => (hw.1 t).trans (htrace t).symm)
    (Lp.ext (hw.2.trans hvalue.symm))

/-- Multiplication of two fields in the periodic time intersection. -/
def periodicSobolevTimeZProduct {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (hs : 4 ≤ s)
    (u v : periodicSobolevTimeZ hT s) : periodicSobolevTimeZ hT s :=
  (exists_periodicSobolevTimeZ_product hT s hs u v).choose

theorem periodicSobolevTimeZProduct_spec {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (hs : 4 ≤ s)
    (u v : periodicSobolevTimeZ hT s) :
    let z := periodicSobolevTimeZProduct hT s hs u v
    (∀ t, z.val.1 t = periodicUnitSobolevProduct s hs (u.val.1 t) (v.val.1 t)) ∧
    z.val.2.val =ᵐ[volume.restrict (Ioc 0 T)]
      (fun t => periodicUnitSobolevProduct (s + 1) (by omega) (u.val.2.val t) (v.val.2.val t)) ∧
    periodicSobolevTimeZSumNorm z ≤
      (4 * (2 : ℝ) ^ (s + 2)) * (periodicSobolevTimeZSumNorm u * periodicSobolevTimeZSumNorm v) :=
  (exists_periodicSobolevTimeZ_product hT s hs u v).choose_spec

end
end DufetelleMath.MathematicalFinance
