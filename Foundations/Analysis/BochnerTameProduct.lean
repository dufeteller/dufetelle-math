/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.L2Space

/-! A mixed uniform and square-integrable estimate for bilinear maps. -/

open MeasureTheory
open scoped ENNReal

namespace DufetelleMath.Analysis

/-- A spatial product estimate that loses one factor to a weaker norm
yields a Bochner L² bound when those weaker norms are bounded in time. -/
theorem exists_tame_bilinear_memLp_two {α E V W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : E →L[ℝ] E →L[ℝ] W) (R : E →L[ℝ] V)
    {C U V₀ : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V₀)
    (hM : ∀ x y, ‖M x y‖ ≤ C * (‖R x‖ * ‖y‖ + ‖x‖ * ‖R y‖))
    (u v : Lp E 2 μ) (hu : ∀ᵐ t ∂μ, ‖R (u t)‖ ≤ U) (hv : ∀ᵐ t ∂μ, ‖R (v t)‖ ≤ V₀) :
    ∃ z : Lp W 2 μ, z =ᵐ[μ] (fun t => M (u t) (v t)) ∧ ‖z‖ ≤ C * (U * ‖v‖ + V₀ * ‖u‖) := by
  let L (w : Lp E 2 μ) := ((Lp.memLp w).norm).toLp (fun t => ‖w t‖)
  have Le (w : Lp E 2 μ) : L w =ᵐ[μ] fun t => ‖w t‖ := MemLp.coeFn_toLp _
  have Ln (w : Lp E 2 μ) : ‖L w‖ = ‖w‖ := by
    dsimp only [L]
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable w)]
  let S := U • L v + V₀ • L u
  let G := C • S
  let F (t : α) := M (u t) (v t)
  have cApply : Continuous (fun p : (E →L[ℝ] W) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have Hmeas : AEStronglyMeasurable F μ :=
    cApply.comp_aestronglyMeasurable ((M.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).prodMk
      (Lp.aestronglyMeasurable v))
  have he : G =ᵐ[μ] fun t => C * (U * ‖v t‖ + V₀ * ‖u t‖) := by
    filter_upwards [Le u, Le v, Lp.coeFn_smul C S, Lp.coeFn_add (U • L v) (V₀ • L u),
      Lp.coeFn_smul U (L v), Lp.coeFn_smul V₀ (L u)] with t leu lev ed ea e₁ e₂
    change (C • S) t = _
    rw [ed]
    change C • ((U • L v + V₀ • L u) t) = _
    rw [ea]
    change C • ((U • L v) t + (V₀ • L u) t) = _
    rw [e₁, e₂]
    change C * (U * L v t + V₀ * L u t) = _
    rw [leu,lev]
  have hFG : ∀ᵐ t ∂μ, ‖F t‖ ≤ G t := by
    filter_upwards [hu,hv,he] with t ht hu' hg
    rw [hg]
    exact (hM (u t) (v t)).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left hu' (norm_nonneg _)).trans_eq (mul_comm _ _))) hC)
  have hF : MemLp F 2 μ := (Lp.memLp G).mono' Hmeas hFG
  refine ⟨hF.toLp F, MemLp.coeFn_toLp _, ?_⟩
  have lb : ‖hF.toLp F‖ ≤ ‖G‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top G)
    have h : ∀ᵐ t ∂μ, ‖F t‖ ≤ (1 : ℝ) * ‖G t‖ :=
      hFG.mono fun t ht => by rw [one_mul]; exact ht.trans (le_abs_self _)
    simpa only [ENNReal.ofReal_one, one_mul] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul Hmeas h 2
  calc
    ‖hF.toLp F‖ ≤ ‖G‖ := lb
    _ ≤ C * (‖U • L v‖ + ‖V₀ • L u‖) := by
      dsimp only [G,S]
      rw [norm_smul, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC
    _ = _ := by
      simp only [norm_smul, Real.norm_of_nonneg hU, Real.norm_of_nonneg hV, Ln]

end DufetelleMath.Analysis
