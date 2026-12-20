import DufetelleMath.MathematicalFinance.FullRankPutQuoteChart
import Foundations.Analysis.PreconditionedTaylorInverse

/-! Transfer centered quote and price remainders to selected individual put coordinates. -/

open InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
local notation "H" => EuclideanSpace ℝ ι

/-- The selected puts inherit the finite calibration budget whenever their
physical derivative and the payoff have the required centered bounds. -/
theorem exists_scoredPutCalibration_with_dual_remainder (μ : ι → Measure Ω)
    (spot : ι → Ω → ℝ) (score : ι → Ω → H) (strike : ι → ℝ)
    (Q : H → H) (DQ : H → H →L[ℝ] H) (P : H → ℝ) (p : H →L[ℝ] ℝ)
    (hQ : ContDiffAt ℝ 1 Q 0) (hP : HasFDerivAt P p 0)
    (hScore : ∀ i x, DQ 0 x i = ⟪scoredPutStrikeRow (μ := μ i) (spot i) (score i) (strike i),x⟫_ℝ)
    (hRank : (Matrix.of fun i j => scoredPutStrikeRow (μ := μ i) (spot i) (score i) (strike i) j).det ≠ 0)
    {Hq Hp r : ℝ} (hHq : 0 ≤ Hq) (hHp : 0 ≤ Hp) (hr : 0 < r)
    (hD : ∀ x ∈ closedBall (0 : H) r, HasFDerivAt Q (DQ x) x)
    (hC : ContinuousOn DQ (closedBall (0 : H) r))
    (hMod : ∀ x ∈ closedBall (0 : H) r, ‖DQ x-DQ 0‖ ≤ Hq*‖x‖)
    (hPrice : ∀ x ∈ closedBall (0 : H) r, |P x-P 0-p x| ≤ Hp/2*‖x‖^2) :
    ∃ (L ρ : ℝ) (risk : H →L[ℝ] ℝ), 0 < L ∧ 0 < ρ ∧ ρ ≤ r ∧ risk.comp (DQ 0) = p ∧
      ∀ d : H, ‖d‖ ≤ ρ/(2*L) → ∃ x ∈ closedBall (0 : H) ρ,
        Q x-Q 0 = d ∧ ‖x‖ ≤ 2*L*‖d‖ ∧
        (∀ y ∈ closedBall (0 : H) ρ, Q y-Q 0 = d → y = x) ∧
        |P x-P 0-risk d| ≤ (Hp+‖risk‖*Hq)/2*(2*L)^2*‖d‖^2 := by
  obtain ⟨_,E,_,_,_,hE,_,_⟩ := exists_scoredPutQuoteChart_of_det_ne_zero μ spot score strike Q P (DQ 0) p
    hQ (hD 0 (mem_closedBall_self hr.le)) hP hScore hRank
  let L := 1+‖E.symm.toContinuousLinearMap‖
  have hL : 0 < L := by positivity
  have hInv : ‖E.symm.toContinuousLinearMap‖ ≤ L := by dsimp only [L]; linarith
  let R := 1/(2*(1+L*Hq))
  let ρ := min r R
  have hDen : 0 < 2*(1+L*Hq) := by positivity
  have hR : 0 < R := div_pos zero_lt_one hDen
  have hρ : 0 < ρ := lt_min hr hR
  have hρr : ρ ≤ r := min_le_left _ _
  have hSmall : L*Hq*ρ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right r R) (mul_nonneg hL.le hHq)).trans ?_
    change L*Hq*(1/(2*(1+L*Hq))) ≤ 1/2
    rw [mul_one_div]
    apply (div_le_iff₀ hDen).mpr
    linarith
  let S := closedBall (0 : H) ρ
  have hS : S ⊆ closedBall (0 : H) r := closedBall_subset_closedBall hρr
  let risk := p.comp E.symm.toContinuousLinearMap
  have hCancel : risk.comp (DQ 0) = p := by
    ext x : 1
    rw [← hE]
    exact congrArg p (E.symm_apply_apply x)
  refine ⟨L,ρ,risk,hL,hρ,hρr,hCancel,fun d hd => ?_⟩
  obtain ⟨x,hx,hxQ,hUnique,hNorm,l,hl,hRem⟩ := exists_finite_smile_calibration_with_dual_remainder
    Q DQ E P p hL hHq hHp hρ.le hE.symm hInv (fun y hy => hD y (hS hy)) (hC.mono hS)
    (fun y hy => hMod y (hS hy)) hSmall (fun y hy => hPrice y (hS hy)) hd
  have he : l = risk := by
    ext y : 1
    have hs := DFunLike.congr_fun hl (E.symm y)
    change l (E (E.symm y)) = risk y at hs
    rwa [E.apply_symm_apply] at hs
  exact ⟨x,hx,hxQ,hNorm,hUnique,he ▸ hRem⟩

end DufetelleMath.MathematicalFinance
