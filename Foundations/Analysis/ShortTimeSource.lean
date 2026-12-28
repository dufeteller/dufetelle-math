/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedSourceBranch
import Foundations.Analysis.TimeEnergyOperator
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Constant extension of continuous time data and cutoffs for Bochner sources. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Time (T : ℝ) := ↥(Icc 0 T)

/-- Extend time data continuously by their last value after the shorter interval. -/
def continuousInitialIntervalExtension {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ) :
    C(Time τ, E) →L[ℝ] C(Time T, E) :=
  ContinuousMap.compCLM (R := ℝ) E (clampTimeInterval hτ |>.comp ⟨Subtype.val, continuous_subtype_val⟩)

/-- Constant extension preserves the supremum norm on a longer interval. -/
theorem norm_continuousInitialIntervalExtension {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (f : C(Time τ, E)) : ‖continuousInitialIntervalExtension hτ T f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t =>
      ContinuousMap.norm_coe_le_norm f (clampTimeInterval hτ t.val)
  · apply (ContinuousMap.norm_le f (norm_nonneg _)).mpr
    intro t
    let q : Time T := ⟨t.val, ⟨t.prop.1, t.prop.2.trans hτT⟩⟩
    have he : continuousInitialIntervalExtension hτ T f q = f t :=
      congrArg f (clampTimeInterval_apply_of_mem hτ t.prop)
    rw [← he]
    exact ContinuousMap.norm_coe_le_norm _ q

omit [NormedSpace ℝ E] in
/-- Cutting a continuous source to the initial interval of length `τ`
gives a Bochner norm bounded by `√τ` times the full supremum norm. -/
theorem exists_L2_initialIntervalSource {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (f : C(Time T, E)) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ g : Lp E 2 μ,
      g =ᵐ[μ] (Ioc 0 τ).indicator (fun t => f (clampTimeInterval (hτ.trans hτT) t)) ∧
      ‖g‖ ≤ Real.sqrt τ * ‖f‖ := by
  intro μ
  let ν := volume.restrict (Ioc 0 τ)
  let F (t : ℝ) := f (clampTimeInterval (hτ.trans hτT) t)
  have cm : Continuous F := f.continuous.comp (clampTimeInterval (hτ.trans hτT)).continuous
  have hb (t : ℝ) : ‖F t‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
  have hm : μ.restrict (Ioc 0 τ) = ν := Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hτT)
  have hF : MemLp F 2 ν := MemLp.of_bound cm.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)
  have hg : MemLp ((Ioc 0 τ).indicator F) 2 μ := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc, hm]
    exact hF
  refine ⟨hg.toLp _, hg.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc, hm]
  have hNorm := eLpNorm_le_of_ae_bound (p := 2) hF.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hmτ : ν univ = ENNReal.ofReal τ := by simp [ν, Real.volume_Ioc]
  rw [hmτ] at hNorm
  calc
    (eLpNorm F 2 ν).toReal ≤ ((ENNReal.ofReal τ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖f‖).toReal :=
      ENNReal.toReal_mono (by finiteness) hNorm
    _ = Real.sqrt τ * ‖f‖ := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hτ,
        ENNReal.toReal_ofReal (norm_nonneg f), Real.sqrt_eq_rpow]
      norm_num

omit [NormedSpace ℝ E] in
/-- On a positive auxiliary horizon, the initial cutoff can meet any prescribed
positive Bochner norm budget. -/
theorem exists_L2_initialIntervalSource_of_budget {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (f : C(Time T, E)) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ (τ : ℝ) (g : Lp E 2 μ), 0 < τ ∧ τ ≤ T ∧
      g =ᵐ[μ] (Ioc 0 τ).indicator (fun t => f (clampTimeInterval hT.le t)) ∧ ‖g‖ ≤ ε := by
  intro μ
  let r := ε / (‖f‖+1)
  let τ := min T (r^2)
  have hr : 0 < r := div_pos hε (by positivity)
  have hτ : 0 < τ := lt_min hT (pow_pos hr _)
  have hτT : τ ≤ T := min_le_left _ _
  obtain ⟨g,hg,hNorm⟩ := exists_L2_initialIntervalSource hτ.le hτT f
  refine ⟨τ,g,hτ,hτT,hg,hNorm.trans ?_⟩
  have hS : Real.sqrt τ ≤ r :=
    (Real.sqrt_le_sqrt (min_le_right T (r^2))).trans_eq (Real.sqrt_sq hr.le)
  have hfrac : ‖f‖ / (‖f‖+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc
    _ ≤ r * ‖f‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg f)
    _ = ε * (‖f‖ / (‖f‖+1)) := by dsimp only [r]; ring
    _ ≤ ε := mul_le_of_le_one_right hε.le hfrac

/-- A continuous source can be cut to an initial interval so the forced
centered equation has an analytic branch on the reduced data radius. -/
theorem exists_analytic_centeredSourceResidual_initial_cutoff
    {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (g : C(Time T, E))
    (rate : X →L[ℝ] Lp E 2 (volume.restrict (Ioc 0 T)))
    (N : WithLp 1 (X × D) → Lp E 2 (volume.restrict (Ioc 0 T)))
    {R B H₁ H₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hN : AnalyticOnNhd ℝ N (Metric.ball 0 R))
    (h₁ : ∀ z, ‖z‖ ≤ R/2 → ‖fderiv ℝ N z‖ ≤ H₁)
    (h₂ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂)
    (hJ : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible)
    (hJnorm : ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B) :
    let μ := volume.restrict (Ioc 0 T)
    let r := min (R/4) ((4*B*H₂)⁻¹)
    let d := min r (r/(4*B*H₁))
    ∃ (τ : ℝ) (f : Lp E 2 μ) (u : D → X),
      0 < τ ∧ τ ≤ T ∧ f =ᵐ[μ] (Ioc 0 τ).indicator (fun t => g (clampTimeInterval hT.le t)) ∧
      (∀ e ∈ Metric.closedBall 0 d, u e ∈ Metric.closedBall 0 r ∧ centeredSourceResidual rate N (u e) e = f) ∧
      AnalyticOnNhd ℝ u (Metric.ball 0 d) := by
  intro μ r d
  have hr : 0 < r := lt_min (by positivity) (inv_pos.mpr (by positivity))
  obtain ⟨τ,f,hτ,hτT,hf,hNorm⟩ := exists_L2_initialIntervalSource_of_budget
    hT (div_pos hr (show 0 < 4*B by positivity)) g
  have hbudget : B * ‖f‖ ≤ r/4 := (mul_le_mul_of_nonneg_left hNorm hB.le).trans_eq (by field_simp)
  obtain ⟨u,hsol,hu,_⟩ := exists_analytic_centeredSourceResidual_forced_branch
    rate N f hR hB hH₁ hH₂ hN h₁ h₂ hJ hJnorm hbudget
  exact ⟨τ,f,u,hτ,hτT,hf,fun e he => ⟨(hsol e he).1,(hsol e he).2.1⟩,hu⟩

/-- If the continuous source represents the reference value of the nonlinear
source, the cutoff cancels the centering term on the initial interval. -/
theorem rate_eq_of_centeredSourceResidual_initial_cutoff
    {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {T τ : ℝ} (hT : 0 ≤ T) (hτT : τ ≤ T) (g : C(Time T, E))
    (rate : X →L[ℝ] Lp E 2 (volume.restrict (Ioc 0 T)))
    (N : WithLp 1 (X × D) → Lp E 2 (volume.restrict (Ioc 0 T)))
    (f : Lp E 2 (volume.restrict (Ioc 0 T))) (u : X) (d : D)
    (hg : N 0 =ᵐ[volume.restrict (Ioc 0 T)] fun t => g (clampTimeInterval hT t))
    (hf : f =ᵐ[volume.restrict (Ioc 0 T)] (Ioc 0 τ).indicator (fun t => g (clampTimeInterval hT t)))
    (hzero : centeredSourceResidual rate N u d = f) :
    rate u =ᵐ[volume.restrict (Ioc 0 τ)] N (WithLp.toLp 1 (u,d)) := by
  let w := N (WithLp.toLp 1 (u,d))
  have he : rate u + N 0 - w = f := hzero
  have hw := (Lp.coeFn_sub (rate u + N 0) w).trans
    ((Lp.coeFn_add (rate u) (N 0)).sub Filter.EventuallyEq.rfl)
  rw [he] at hw
  have hμ : volume.restrict (Ioc 0 τ) ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  filter_upwards [ae_mono hμ hw, ae_mono hμ hg, ae_mono hμ hf,
    ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc] with t h₁ h₂ h₃ ht
  change f t = (rate u) t + (N 0) t - w t at h₁
  rw [indicator_of_mem ht, ← h₂] at h₃
  apply sub_eq_zero.mp
  change (rate u) t - w t = 0
  calc
    _ = ((rate u) t + (N 0) t - w t) - (N 0) t := by abel
    _ = 0 := by rw [← h₁, h₃, sub_self]

end DufetelleMath.Analysis
