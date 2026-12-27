/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantPriceGraph
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import Foundations.Analysis.BochnerSquareDominatedConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! The constant reference state belongs to both stationary energy graphs. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology NNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- At each price center and either factor weight, the stationary constant
reference score is a closed energy state with both derivative coordinates zero. -/
theorem exists_cirClosedEnergyGraph_constant_one {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let μ := cirEnergyMeasure ν rate j heavy
    ∃ u : cirClosedEnergyGraph ν rate μ,
      cirClosedEnergyGraph_component ν rate μ 0 u =ᵐ[μ] (1 : (ℝ × ℝ) → ℝ) ∧
      cirClosedEnergyGraph_component ν rate μ 1 u = 0 ∧ cirClosedEnergyGraph_component ν rate μ 2 u = 0 := by
  intro μ
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let _ : IsFiniteMeasure w := cirPriceBandMeasure_finite j
  let bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let r (n : ℕ) := (n : ℝ)+1
  let l (n : ℕ) (x : ℝ) := bump (x/r n)
  have hr₁ (n : ℕ) : 1 ≤ r n := by dsimp only [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl (n : ℕ) : ContDiff ℝ ∞ (l n) := bump.contDiff.comp (contDiff_id.div_const _)
  have hlC (n : ℕ) : HasCompactSupport (l n) := by
    apply HasCompactSupport.intro (K := Icc (-2*r n) (2*r n)) isCompact_Icc
    intro x hx
    have hab : 2*r n ≤ |x| := by
      by_contra! h
      exact hx (by
        have h₁ := abs_lt.mp h
        exact ⟨by linarith only [h₁.1],h₁.2.le⟩)
    apply bump.zero_of_le_dist
    change 2 ≤ dist (x/r n) 0
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hr₁ n))]
    exact (le_div_iff₀ (lt_of_lt_of_le zero_lt_one (hr₁ n))).2 hab
  have hVal (n : ℕ) (x : ℝ) : 0 ≤ l n x ∧ l n x ≤ 1 := ⟨bump.nonneg,bump.le_one⟩
  obtain ⟨C,hC,hB⟩ := bump.hasCompactSupport.exists_bound_iteratedFDeriv
    (show ContDiff ℝ ∞ (bump : ℝ → ℝ) from bump.contDiff) 1
  have hD (n : ℕ) (x : ℝ) : |deriv (l n) x| ≤ C := by
    have hbc : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
    have h₁ := (hbc.differentiable (by simp) (x/r n)).hasDerivAt
    have h₂ := (hasDerivAt_id x).div_const (r n)
    have hD₀ : deriv (l n) x = deriv bump (x/r n)*(r n)⁻¹ := by
      simpa only [l,Function.comp_def,div_eq_mul_inv,id_eq,one_mul] using (h₁.comp x h₂).deriv
    have hDb : |deriv bump (x/r n)| ≤ C := by
      simpa only [norm_iteratedFDeriv_one,← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs] using hB 1 le_rfl (x/r n)
    rw [hD₀,abs_mul,abs_inv,abs_of_nonneg (le_trans zero_le_one (hr₁ n))]
    exact (mul_le_mul_of_nonneg_right hDb (by positivity)).trans (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (hr₁ n)))
  have hEventually (x : ℝ) : ∀ᶠ n in atTop, l n x = 1 ∧ deriv (l n) x = 0 := by
    have hLarge : Tendsto r atTop atTop := by
      simpa only [r] using (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    filter_upwards [hLarge.eventually_gt_atTop |x|] with n hn
    have hBall : x/r n ∈ Metric.ball (0 : ℝ) bump.rIn := by
      change dist (x/r n) 0 < 1
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (le_trans zero_le_one (hr₁ n))]
      exact (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one (hr₁ n))).2 (by simpa only [one_mul] using hn)
    have hc : ContinuousAt (fun x : ℝ => x/r n) x := (continuous_id.div_const _).continuousAt
    have he := (bump.eventuallyEq_one_of_mem_ball hBall).comp_tendsto hc.tendsto
    have h' : l n =ᶠ[𝓝 x] fun _ => 1 := he
    exact ⟨h'.eq_of_nhds, h'.deriv_eq.trans (deriv_const _ _)⟩
  let jet (n : ℕ) := cirConstantPriceJet ν rate (l n) (deriv (l n))
  let target := cirConstantPriceJet ν rate (fun _ => 1) (fun _ => 0)
  let main := cirConstantPriceJet ν rate (fun _ => 1) (fun _ => 1)
  have hj (n : ℕ) : MemLp (jet n) 2 μ :=
    memLp_cirConstantPriceJet hν hr j heavy ((hl n).continuous.memLp_of_hasCompactSupport (hlC n))
      (((contDiff_infty_iff_deriv.mp (hl n)).2).continuous.memLp_of_hasCompactSupport (hlC n).deriv)
  have htarget : MemLp target 2 μ := memLp_cirConstantPriceJet hν hr j heavy (memLp_const 1) MemLp.zero
  have hm : MemLp main 2 μ := memLp_cirConstantPriceJet hν hr j heavy (memLp_const 1) (memLp_const 1)
  let v (n : ℕ) := (hj n).toLp (jet n)
  let u := htarget.toLp target
  have hv (n : ℕ) : v n ∈ cirClosedEnergyGraph ν rate μ :=
    cirConstantPriceJet_mem_closedEnergyGraph hν hr j heavy (l n) (hl n) (hlC n) (hj n)
  have hs : Tendsto v atTop (𝓝 u) := by
    refine tendsto_Lp_two_of_dominated_convergence v u jet (fun x => (1+C^2)*‖main x‖^2)
      (fun n => (hj n).coeFn_toLp.symm) (hm.norm.integrable_sq.const_mul _) ?_ ?_
    · exact Eventually.of_forall fun n => htarget.coeFn_toLp.mono fun x hx => by
        change u x = target x at hx
        rw [hx,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,Fin.sum_univ_three]
        simp only [Real.norm_eq_abs,sq_abs]
        let k := Real.sqrt (rate*x.2/ν)
        change (l n x.1-1)^2+(k*deriv (l n) x.1-k*0)^2+(0-0 : ℝ)^2 ≤
          (1+C^2)*(1^2+(k*1)^2+0^2)
        simp only [mul_zero,mul_one,one_pow,zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero,add_zero]
        have hl₀ := hVal n x.1
        have h₁ : (l n x.1-1)^2 ≤ 1 := by nlinarith only [hl₀.1,hl₀.2,mul_nonneg hl₀.1 (sub_nonneg.mpr hl₀.2)]
        have h₂ : (deriv (l n) x.1)^2 ≤ C^2 := by
          nlinarith only [sq_abs (deriv (l n) x.1),pow_le_pow_left₀ (abs_nonneg _) (hD n x.1) 2]
        have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Real.sqrt (rate*x.2/ν)))
        rw [mul_pow]
        change k^2*(deriv (l n) x.1)^2 ≤ k^2*C^2 at h₃
        nlinarith only [h₁,h₃,sq_nonneg C,sq_nonneg k]
    · exact htarget.coeFn_toLp.mono fun x hx => by
        change u x = target x at hx
        rw [hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hEventually x.1] with n hn
        simp only [jet,target,cirConstantPriceJet,hn.1,hn.2]
  have hu : u ∈ cirClosedEnergyGraph ν rate μ :=
    (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure.mem_of_tendsto hs (Eventually.of_forall hv)
  let U : cirClosedEnergyGraph ν rate μ := ⟨u,hu⟩
  have hObs (i : Fin 3) : cirClosedEnergyGraph_component ν rate μ i U =ᵐ[μ] fun x => target x i := by
    let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
    exact (P.coeFn_compLpL u).trans (htarget.coeFn_toLp.mono fun x h => congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y i) h)
  refine ⟨U,?_,Lp.ext ?_,Lp.ext ?_⟩
  · exact (hObs 0).mono (fun x hx => hx)
  · exact (hObs 1).trans ((show (fun x => target x 1) =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) from ae_of_all _ fun x => by simp [target,cirConstantPriceJet]).trans (Lp.coeFn_zero ℝ 2 μ).symm)
  · exact (hObs 2).trans ((show (fun x => target x 2) =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) from ae_of_all _ fun x => by simp [target,cirConstantPriceJet]).trans (Lp.coeFn_zero ℝ 2 μ).symm)

end DufetelleMath.MathematicalFinance
