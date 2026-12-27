/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerOperatorComposition
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Uniform Taylor estimates for translations on bounded Bochner classes. -/

open Filter MeasureTheory Asymptotics
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- An almost-everywhere uniform bound controls the norm of a bounded
Bochner class. -/
theorem norm_boundedBochnerClass_le (u : Lp X ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ C) : ‖u‖ ≤ C := by
  have he : eLpNorm u ⊤ μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    exact eLpNormEssSup_le_of_ae_bound h
  have h₀ := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rwa [← Lp.norm_def,ENNReal.toReal_ofReal hC] at h₀

/-- An essentially uniform quadratic Taylor remainder yields a derivative
in the bounded Bochner norm. -/
theorem hasDerivAt_bochnerTopTranslation_of_uniform_remainder (Q : ℝ → X →L[ℝ] X)
    (h₀ : Q 0 = ContinuousLinearMap.id ℝ X) (u v : Lp X ⊤ μ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ d : ℝ, ∀ᵐ x ∂μ, ‖Q d (u x)-u x-d • v x‖ ≤ K*|d|^2) :
    HasDerivAt (fun d => (Q d).compLpL ⊤ μ u) v 0 := by
  let U (d : ℝ) := (Q d).compLpL ⊤ μ u
  have hU₀ : U 0 = u := by
    change (Q 0).compLpL ⊤ μ u = u
    rw [h₀,compLpL_id,ContinuousLinearMap.id_apply]
  change HasDerivAt U v 0
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hSmall : ∀ᶠ d : ℝ in 𝓝 0, K*|d| ≤ ε := by
    have hCont : Continuous (fun d : ℝ => K*|d|) := continuous_const.mul continuous_abs
    have he : (fun d : ℝ => K*|d|) 0 < ε := by simpa using hε
    exact (hCont.continuousAt.tendsto.eventually (gt_mem_nhds he)).mono fun _ hd => hd.le
  filter_upwards [hSmall] with d hd
  rw [hU₀,sub_zero,Real.norm_eq_abs]
  have hSq : ‖U d-u-d • v‖ ≤ K*|d|^2 := by
    apply norm_boundedBochnerClass_le _ (by positivity)
    filter_upwards [h d,(Q d).coeFn_compLpL u,Lp.coeFn_sub (U d) u,
      Lp.coeFn_sub (U d-u) (d • v),Lp.coeFn_smul d v] with x hx hQ hu hsub hs
    change U d x = _ at hQ
    rwa [hsub,Pi.sub_apply,hu,Pi.sub_apply,hQ,hs,Pi.smul_apply]
  refine hSq.trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

end DufetelleMath.Analysis
