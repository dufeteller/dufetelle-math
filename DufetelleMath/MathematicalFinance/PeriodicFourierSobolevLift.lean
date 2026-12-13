import DufetelleMath.MathematicalFinance.PeriodicFourierTrialLift

/-! Finite Fourier lifting between periodic Sobolev orders. -/

open MeasureTheory LSV LSV.CommonMarginal
open scoped InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H (x y : ℝ) (s : ℕ) := periodicSobolevHn x y s
private abbrev Freq := Fin 2 → ℤ

/-- Project the lower jet into the selected Fourier modes and lift the
result to the higher Sobolev order. -/
def periodicSobolevFourierLift {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) : H x y r →L[ℝ] H x y s :=
  let P := (periodicSobolevFourierTruncation hx hy r S).codRestrict _
    (periodicSobolevFourierTruncation_mem_trial hx hy r S)
  let e := periodicSobolevFourierTrialRestrictEquiv hx hy hrs S
  (periodicSobolevFourierTrial hx hy s S).subtypeL.comp (e.symm.toContinuousLinearMap.comp P)

theorem periodicSobolevFourierLift_mem_trial {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) (u : H x y r) :
    periodicSobolevFourierLift hx hy hrs S u ∈ periodicSobolevFourierTrial hx hy s S :=
  ((periodicSobolevFourierTrialRestrictEquiv hx hy hrs S).symm
    ⟨periodicSobolevFourierTruncation hx hy r S u,periodicSobolevFourierTruncation_mem_trial hx hy r S u⟩).prop

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Restricting the lifted jet gives exactly the original finite Fourier cutoff. -/
theorem periodicSobolevHnRestrict_fourierLift {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) (u : H x y r) :
    periodicSobolevHnRestrict x y hrs (periodicSobolevFourierLift hx hy hrs S u) =
      periodicSobolevFourierTruncation hx hy r S u := by
  let e := periodicSobolevFourierTrialRestrictEquiv hx hy hrs S
  let v : periodicSobolevFourierTrial hx hy r S :=
    ⟨periodicSobolevFourierTruncation hx hy r S u,periodicSobolevFourierTruncation_mem_trial hx hy r S u⟩
  have hc := periodicSobolevFourierTrialRestrictEquiv_apply hx hy hrs S (e.symm v)
  rw [show periodicSobolevFourierTrialRestrictEquiv hx hy hrs S (e.symm v) = v from e.apply_symm_apply v] at hc
  exact hc.symm

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- Each high derivative of a lifted cutoff has the Fourier coefficient
of the truncated value multiplied by the corresponding derivative symbol. -/
theorem periodicSobolevFourierLift_fourier_tests {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (S : Finset Freq) (u : H x y r)
    (a : PeriodicDerivativeIndex s) (n : Freq) :
    let μ := (cellMeasure x).prod (cellMeasure y)
    let b := rectangleFourierBasis hx hy
    let C := Complex.ofRealCLM.compLpL 2 μ
    let z₀ : PeriodicDerivativeIndex r := ⟨(0,0),by simp⟩
    ⟪b n,C ((periodicSobolevFourierLift hx hy hrs S u).val a)⟫_ℂ =
      rectangleDerivativeMultiplier x (n 0)^(a.val.1 : ℕ) *
        (rectangleDerivativeMultiplier y (n 1)^(a.val.2 : ℕ) *
          ⟪b n,C ((periodicSobolevFourierTruncation hx hy r S u).val z₀)⟫_ℂ) := by
  intro μ b C z₀
  let v := periodicSobolevFourierLift hx hy hrs S u
  have hv := periodicSobolevHn_fourier_tests hx hy s v a n
  have h := congrArg (fun q : H x y r => q.val z₀)
    (periodicSobolevHnRestrict_fourierLift hx hy hrs S u)
  change v.val (⟨(0,0),by simp⟩ : PeriodicDerivativeIndex s) =
    (periodicSobolevFourierTruncation hx hy r S u).val z₀ at h
  dsimp only at hv
  rw [h] at hv
  exact hv

end
end DufetelleMath.MathematicalFinance
