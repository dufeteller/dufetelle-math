/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedIncrements

/-! Analytic increments on the same branch as the observed physical states. -/

open Metric
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Y Ω ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (η : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z Ω δ.1 δ.2)
    (p : ∀ j, Θ → κ → Z → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (M N : ℝ)

    (U : Y → X → Prop) (H : ℝ) (stationary : Bool) (r d : ℝ)

    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → Ω → ℝ) (A ε : ℝ)

/-- The state and the two scalar increments are analytic in the market.
The same solution has all properties supplied by the physical branch. -/
def HasObservedIncrementBranch (Good : E → X → Prop) (tol : ℝ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ (u : E → X) (g : E → Z × Z), AnalyticOnNhd ℝ u (ball 0 ε) ∧
    AnalyticOnNhd ℝ g (ball 0 ε) ∧ ∀ w ∈ closedBall (0 : E) ε,
    Good w (u w) ∧ ‖g w‖ < tol ∧ MatchesCIRObservedIncrements D p a b (m w) (u w) (g w)

theorem HasObservedMarketBranchWith.increments
    [hc : letI := δ.1; CompleteSpace Z] [hx : CompleteNormedState σ]
    {Good : E → X → Prop} {tol γ : ℝ} (htol : 0 < tol) (hd : A*ε < d)
    (hr : IsCIRBranchRadius ((@PointwiseBanachAlgebraData.bound Z Ω δ.1 δ.2 D : ℝ) * max K L)
      (H*M) (H*N) r d γ)
    (hi : r ≤ cirIncrementRadius ((@PointwiseBanachAlgebraData.bound Z Ω δ.1 δ.2 D : ℝ) * max K L) tol)
    (hinj : ∀ l k, (∀ j t i, p j t i l = p j t i k) → l = k)
    (hf : letI := δ.1; letI := δ.2; letI := η.1
          stationary = true → ∀ y, R D.one D.one y → H*‖y‖ ≤ γ)
    (hu : HasObservedMarketBranchWith σ δ η D p a b K L R V M N U H stationary r d m A ε Good) :
    HasObservedIncrementBranch σ δ D p a b m ε Good tol := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ := η.1
  let _ := η.2
  let _ : CompleteSpace X := hx
  obtain ⟨P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,_,_,hJ,ej,hs,hu',hg⟩ := hu
  let F := if stationary then S (D.one,D.one) else 0
  have ht : ‖-T‖ ≤ H := (norm_neg T).trans_le hT
  have hF : ‖(-T) F‖ ≤ γ := by
    by_cases h : stationary = true
    · refine ((-T).le_opNorm _).trans ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_)
      exact hf h F (by rw [show F = S (D.one,D.one) from ite_eq_left h]; exact es _ _)
    · rw [show F = 0 from ite_eq_right h,map_zero,norm_zero]
      exact hr.1.forcing_pos.le
  obtain ⟨v,ha,hv⟩ := exists_analytic_cirSourcePair D P Q S B (-T)
    (hP.trans (le_max_left K L)) (hQ.trans (le_max_right K L)) hS hB ht hr F hF hs
  obtain ⟨u,ha',hsol,_⟩ := hu'
  have hj (w : E) (hw : w ∈ closedBall (0 : E) ε) : J w ∈ ball 0 d :=
    mem_ball_zero_iff.mpr (((J.le_opNorm w).trans (mul_le_mul hJ (mem_closedBall_zero_iff.mp hw)
      (norm_nonneg _) ((norm_nonneg J).trans hJ))).trans_lt hd)
  refine ⟨u,v ∘ J,ha',fun w hw => (ha _ (hj w (ball_subset_closedBall hw))).comp (J.analyticAt w),?_⟩
  intro w hw
  have hx' := hsol w hw
  have hw' := ball_subset_closedBall (hj w hw)
  have hH := (norm_nonneg T).trans hT
  have hpt := hx'.2.1
  obtain ⟨z,hz,_⟩ := hpt
  have he := hv (J w) hw' (u w) hx'.1 hx'.2.1 z hz
  refine ⟨hg w hw _ hx'.1 hx'.2.1,?_,?_⟩
  · change ‖v (J w)‖ < tol
    rw [← he]
    exact IsCIRPositivePair.norm_base_lt_of_branch D P Q hP hQ
      (mul_nonneg hH ((norm_nonneg S).trans hS)) (mul_nonneg hH ((norm_nonneg B).trans hB))
      hr hi htol (mem_closedBall_zero_iff.mp hw') (mem_closedBall_zero_iff.mp hx'.1) hz
  · change MatchesCIRObservedIncrements D p a b (m w) (u w) (v (J w))
    rw [← he]
    exact matchesCIRObservedIncrements_of_positive D p a b P Q ep eq hinj (J w) (m w)
      (ej w) (u w) z hz

end DufetelleMath.MathematicalFinance
