/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothNegativePart
import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph

/-! Smooth negative parts preserve the CIR weighted energy core. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Smooth truncation at zero keeps the compact interior support. -/
noncomputable def cirInteriorTest_smoothNegativePart {ε : ℝ} (hε : 0 < ε) (u : cirInteriorTests) :
    cirInteriorTests := by
  let f := smoothNegativePart ε ∘ u.val
  have h := u.property
  have hSupp : Function.support f ⊆ Function.support u.val := by
    intro z hz h₀
    exact hz (smoothNegativePart_zero_of_nonneg hε (le_of_eq h₀.symm))
  refine ⟨f,(contDiff_smoothNegativePart ε).comp h.1,h.2.1.mono' (hSupp.trans (subset_tsupport u.val)),?_⟩
  exact (closure_mono hSupp).trans h.2.2

/-- On the compact interior core the negative-part approximation can only
decrease the weighted norm, at either factor weight. -/
theorem cirInteriorTestJet_smoothNegativePart_norm_le {ν rate ε : ℝ}
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ]
    (hε : 0 < ε) (u : cirInteriorTests) :
    ‖cirInteriorTestJetLinearMap ν rate μ (cirInteriorTest_smoothNegativePart hε u)‖ ≤
      ‖cirInteriorTestJetLinearMap ν rate μ u‖ := by
  let v := cirInteriorTest_smoothNegativePart hε u
  change ‖cirInteriorTestJetLinearMap ν rate μ v‖ ≤ ‖cirInteriorTestJetLinearMap ν rate μ u‖
  have hpt (z : ℝ × ℝ) :
      ‖cirEnergyJet ν rate v.val z‖ ≤ ‖cirEnergyJet ν rate u.val z‖ := by
    have hu : ContDiff ℝ ∞ u.val := u.property.1
    have hX (p : ℝ × ℝ) :
        fderiv ℝ v.val z p = (-Real.smoothTransition ((-(u.val z))/ε))*fderiv ℝ u.val z p := by
      have he := (hasDerivAt_smoothNegativePart ε (u.val z)).comp_hasFDerivAt z
        (hu.differentiable (by simp) z).hasFDerivAt
      change fderiv ℝ (smoothNegativePart ε ∘ u.val) z p = _
      rw [he.fderiv]
      rfl
    have hA : |v.val z| ≤ |u.val z| := by
      obtain ⟨h₀,h₁,_⟩ := smoothNegativePart_error hε (u.val z)
      change |smoothNegativePart ε (u.val z)| ≤ _
      rw [abs_of_nonneg h₀]
      exact h₁.trans (max_le (abs_nonneg _) (neg_le_abs _))
    have hB (p : ℝ × ℝ) : |fderiv ℝ v.val z p| ≤ |fderiv ℝ u.val z p| := by
      rw [hX,abs_mul,abs_neg,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    simp only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,cirEnergyJet,Real.norm_eq_abs]
    have h₀ : |v.val z|^2 ≤ |u.val z|^2 := pow_le_pow_left₀ (abs_nonneg _) hA 2
    have h₁ : |Real.sqrt (rate*z.2/ν)*fderiv ℝ v.val z (1,0)|^2 ≤
        |Real.sqrt (rate*z.2/ν)*fderiv ℝ u.val z (1,0)|^2 := by
      simp only [abs_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hB (1,0)) (abs_nonneg _)) 2
    have h₂ : |Real.sqrt z.2*fderiv ℝ v.val z (0,1)|^2 ≤ |Real.sqrt z.2*fderiv ℝ u.val z (0,1)|^2 := by
      simp only [abs_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hB (0,1)) (abs_nonneg _)) 2
    exact add_le_add (add_le_add h₀ h₁) h₂
  have he (f : cirInteriorTests) := (memLp_cirEnergyJet ν rate μ f).coeFn_toLp
  simpa only [one_mul] using
    (show ‖cirInteriorTestJetLinearMap ν rate μ v‖ ≤ 1*‖cirInteriorTestJetLinearMap ν rate μ u‖ from by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [he u,he v] with z hu hv
      change ‖cirInteriorTestJetLinearMap ν rate μ v z‖ ≤ 1*‖cirInteriorTestJetLinearMap ν rate μ u z‖
      rw [one_mul]
      exact (congrArg norm hv).le.trans ((hpt z).trans (congrArg norm hu).symm.le))

end DufetelleMath.MathematicalFinance
