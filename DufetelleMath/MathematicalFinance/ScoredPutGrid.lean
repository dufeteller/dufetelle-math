/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.QuantizedStrikeGridSelection
import DufetelleMath.MathematicalFinance.FiniteMeasurableGridSelector
import DufetelleMath.MathematicalFinance.PutStrikeScoreContinuity

/-! A quantitative quoted-strike selection using the actual put payoff and vector score. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
local notation "H" => EuclideanSpace ℝ ι

/-- An invertible strip of scored puts admits a full-rank set of
individual grid quotes under the spectral mesh bound. The grid only
needs to cover strikes at which the strip has nonzero weight. -/
theorem exists_scoredPutGrid_det_ne_zero (μ : ι → Measure Ω) (κ : Measure ℝ)
    (spot : ι → Ω → ℝ) (score : ι → Ω → H) (w : ι → ℝ → ℝ)
    (hs : ∀ i, Measurable (spot i)) (hspot : ∀ i, ∀ᵐ ω ∂μ i, 0 ≤ spot i ω)
    (hscore : ∀ i, Integrable (score i) (μ i)) (hw : ∀ i, Integrable (w i) κ)
    {n : ι → ℕ} (default : ∀ i, Fin (n i)) (grid : ∀ i, Fin (n i) → ℝ)
    (A : H ≃L[ℝ] H) {d L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hScoreBound : ∀ i, (∫ ω, ‖score i ω‖ ∂μ i) ≤ L)
    (hCover : ∀ i, ∀ᵐ k ∂κ, w i k ≠ 0 → ∃ j, |grid i j-k| ≤ d)
    (hA : ∀ i x, A x i = ⟪(∫ k, w i k • scoredPutStrikeRow (μ := μ i) (spot i) (score i) k ∂κ),x⟫_ℝ)
    (hGrid : ‖A.symm.toContinuousLinearMap‖*(d*L*Real.sqrt (∑ i, (∫ k, |w i k| ∂κ)^2)) < 1) :
    ∃ k : ∀ i, Fin (n i),
      (Matrix.of fun i j => scoredPutStrikeRow (μ := μ i) (spot i) (score i) (grid i (k i)) j).det ≠ 0 := by
  classical
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let u (i : ι) := scoredPutStrikeRow (μ := μ i) (spot i) (score i)
  let cell (i : ι) (j : Fin (n i)) : Set ℝ := {k | |grid i j-k| ≤ d}
  have hCell (i : ι) (j : Fin (n i)) : MeasurableSet (cell i j) := by
    have hc : Continuous (fun k : ℝ => |grid i j-k|) := continuous_abs.comp (continuous_const.sub continuous_id)
    exact measurableSet_le hc.measurable measurable_const
  choose sel hCells hSelect using fun i => exists_measurable_first_gridCell (default i) (cell i) (hCell i)
  have hRound (i : ι) : ∀ᵐ k ∂κ, w i k ≠ 0 → |grid i (sel i k)-k| ≤ d :=
    (hCover i).mono fun k hk hn => hSelect i k (hk hn)
  have hU (i : ι) : Continuous (u i) := continuous_scoredPutStrikeRow (hs i) (hspot i) (hscore i)
  have hLip (i : ι) (k l : ℝ) : ‖u i k-u i l‖ ≤ L*|k-l| :=
    (norm_scoredPutStrikeRow_sub_le (hs i) (hspot i) (hscore i) k l).trans
      ((mul_le_mul_of_nonneg_left (hScoreBound i) (abs_nonneg _)).trans_eq (mul_comm _ _))
  let C (i : ι) := ∑ j : Fin (n i), ‖u i (grid i j)‖
  have hb (i : ι) (j : Fin (n i)) : ‖u i (grid i j)‖ ≤ C i :=
    Finset.single_le_sum (f := fun j => ‖u i (grid i j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have hi (i : ι) : Integrable (fun k => w i k • u i k) κ := by
    apply ((hw i).norm.const_mul (d*L+C i)).mono'
      ((hw i).aestronglyMeasurable.smul (hU i).aestronglyMeasurable)
    filter_upwards [hRound i] with k hk
    change ‖w i k • u i k‖ ≤ (d*L+C i)*‖w i k‖
    by_cases hwk : w i k = 0
    · simp [hwk]
    rw [norm_smul,Real.norm_eq_abs,mul_comm (d*L+C i)]
    have he : ‖u i k-u i (grid i (sel i k))‖ ≤ d*L := by
      refine (hLip i k _).trans ?_
      rw [abs_sub_comm,mul_comm d L]
      exact mul_le_mul_of_nonneg_left (hk hwk) hL
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (norm_le_norm_sub_add (u i k) (u i (grid i (sel i k)))).trans
      (add_le_add he (hb i (sel i k)))
  have hj (i : ι) : Integrable (fun k => w i k • u i (grid i (sel i k))) κ := by
    have hMeas : Measurable (sel i) := measurable_to_countable' (hCells i)
    have hval : Measurable (fun j : Fin (n i) => u i (grid i j)) := measurable_of_countable _
    refine (hw i).smul_bdd (C i) (hval.comp hMeas).aestronglyMeasurable ?_
    exact ae_of_all _ fun k => hb i (sel i k)
  exact exists_individual_gridStrikes_of_rounding κ u w grid sel A hd hL hCells hw hLip hRound hi hj hA hGrid

end DufetelleMath.MathematicalFinance
