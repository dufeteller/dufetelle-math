import Foundations.Analysis.AnalyticTerminalPayoff

/-! Analytic terminal prices with an initial trace supplied by earlier data. -/

open Filter
open scoped Topology ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- An analytic initial trace supplied by earlier market data can be
composed with the local later-state branch. The early direction enters
the same source adjoint through the derivative of the supplied trace. -/
theorem exists_analytic_branch_and_terminalPayoff_of_supplied_trace
    {A D B X Y V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (D × B) × X → Y) (b : A → B) (a : A) (d : D) (u : X)
    (hb : AnalyticAt ℝ b a) (hF : AnalyticAt ℝ F ((d,b a),u))
    (hJ : (fderiv ℝ F ((d,b a),u) ∘L ContinuousLinearMap.inr ℝ (D × B) X).IsInvertible)
    (tr : X →L[ℝ] V) (pay : V →L[ℝ] ℝ) :
    let J := fderiv ℝ F ((d,b a),u) ∘L ContinuousLinearMap.inr ℝ (D × B) X
    let S := -(fderiv ℝ F ((d,b a),u) ∘L ContinuousLinearMap.inl ℝ (D × B) X)
    ∃ w : A × D → X, w (a,d) = u ∧ AnalyticAt ℝ w (a,d) ∧
      (∀ᶠ q in 𝓝 (a,d), F ((q.2,b q.1),w q) = F ((d,b a),u)) ∧
      AnalyticAt ℝ (fun q => pay (tr (w q))) (a,d) ∧
      ∀ q : A × D, fderiv ℝ (fun q => pay (tr (w q))) (a,d) q =
        terminalTraceTransposition J tr pay (S (q.2,fderiv ℝ b a q.1)) := by
  intro J S
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  have hForm : ContDiffAt ℝ ω F ((d,b a),u) := hF.contDiffAt
  let ψ := hForm.implicitFunction hω hJ
  have hψ : AnalyticAt ℝ ψ (d,b a) := (hForm.contDiffAt_implicitFunction hω hJ).analyticAt
  have hψ₀ : ψ (d,b a) = u := hForm.implicitFunction_apply_self hω hJ
  have hEq : ∀ᶠ e in 𝓝 (d,b a), F (e,ψ e) = F ((d,b a),u) :=
    hForm.eventually_apply_implicitFunction hω hJ
  let e := fun q : A × D => (q.2,b q.1)
  have he : AnalyticAt ℝ e (a,d) := analyticAt_snd.prod (hb.comp analyticAt_fst)
  have hDe : HasFDerivAt e
      ((ContinuousLinearMap.snd ℝ A D).prod
        ((fderiv ℝ b a).comp (ContinuousLinearMap.fst ℝ A D))) (a,d) :=
    (ContinuousLinearMap.snd ℝ A D).hasFDerivAt.prodMk
      (hb.differentiableAt.hasFDerivAt.comp (a,d) (ContinuousLinearMap.fst ℝ A D).hasFDerivAt)
  have hEq' : ∀ᶠ e in 𝓝 (d,b a), F (e,ψ e) = F ((d,b a),ψ (d,b a)) := by
    simpa only [hψ₀] using hEq
  have hF' : AnalyticAt ℝ F ((d,b a),ψ (d,b a)) := by simpa only [hψ₀] using hF
  have hJ' : (fderiv ℝ F ((d,b a),ψ (d,b a)) ∘L ContinuousLinearMap.inr ℝ (D × B) X).IsInvertible := by
    simpa only [hψ₀] using hJ
  obtain ⟨hPrice,hPriceD⟩ := analytic_terminalPayoff_and_fderiv_of_branch
    hψ hF' hEq' hJ' tr pay 0
  simp only [zero_add,hψ₀] at hPrice hPriceD
  let w := ψ ∘ e
  have hWprice : AnalyticAt ℝ (fun q : A × D => pay (tr (w q))) (a,d) := by
    change AnalyticAt ℝ ((fun p : D × B => pay (tr (ψ p))) ∘ e) (a,d)
    exact AnalyticAt.comp (f := e) (g := fun p : D × B => pay (tr (ψ p))) hPrice he
  refine ⟨w,hψ₀,AnalyticAt.comp (f := e) hψ he,he.continuousAt.eventually hEq,hWprice,fun q => ?_⟩
  have hDeriv := hPrice.differentiableAt.hasFDerivAt.comp (a,d) hDe
  rw [show (fun q => pay (tr (w q))) = (fun e => pay (tr (ψ e))) ∘ e from rfl,
    hDeriv.fderiv]
  exact hPriceD _

end DufetelleMath.Analysis
