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

end DufetelleMath.Analysis
