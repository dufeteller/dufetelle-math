import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Occupation moments for the finite-contrast variance clock. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- One-time expectation of the autonomous factor weighted by the spot profile. -/
noncomputable def varianceClockOccupation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V X : Ω → ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ ω, V ω * w (X ω) ∂μ

/-- A pointwise contrast band bounds the occupied moment by the
factor mean times the endpoints of the band. -/
theorem varianceClockOccupation_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V X : Ω → ℝ} {w : ℝ → ℝ} {lower upper : ℝ} (hl : 0 ≤ lower)
    (hV : Integrable V μ) (hV₀ : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hX : AEMeasurable X μ) (hw : Measurable w) (hW : ∀ x, w x ∈ Icc lower upper) :
    varianceClockOccupation μ V X w ∈
      Icc (lower * ∫ ω, V ω ∂μ) (upper * ∫ ω, V ω ∂μ) := by
  have hProd : Integrable (fun ω => V ω * w (X ω)) μ := by
    apply hV.mul_bdd (c := upper) (hw.comp_aemeasurable hX).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      change ‖w (X ω)‖ ≤ upper
      rw [Real.norm_eq_abs, abs_of_nonneg (hl.trans (hW _).1)]
      exact (hW _).2)
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae (hV.const_mul lower) hProd
      (hV₀.mono (fun ω h => by
        change lower * V ω ≤ V ω * w (X ω)
        rw [mul_comm lower]
        exact mul_le_mul_of_nonneg_left (hW _).1 h))
  · rw [← integral_const_mul]
    exact integral_mono_ae hProd (hV.const_mul upper)
      (hV₀.mono (fun ω h => by
        change V ω * w (X ω) ≤ upper * V ω
        rw [mul_comm upper]
        exact mul_le_mul_of_nonneg_left (hW _).2 h))

/-- Time continuity uses only L¹ continuity of the factor and
almost-sure continuity of the spot paths, for a bounded continuous weight. -/
theorem continuous_varianceClockOccupation {Ω ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace ι] [FirstCountableTopology ι] {μ : Measure Ω}
    {V X : ι → Ω → ℝ} {w : ℝ → ℝ} {W : ℝ}
    (hV : ∀ t, Integrable (V t) μ)
    (hDV : ∀ t, Tendsto (fun s => ∫ ω, |V s ω - V t ω| ∂μ) (𝓝 t) (𝓝 0))
    (hX : ∀ t, AEMeasurable (X t) μ)
    (hXC : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hw : Continuous w) (hW : ∀ z, |w z| ≤ W) :
    Continuous (fun t => varianceClockOccupation μ (V t) (X t) w) := by
  rw [continuous_iff_continuousAt]
  intro t
  let f := fun s ω => (V s ω - V t ω) * w (X s ω)
  let g := fun s ω => V t ω * w (X s ω)
  have hMeas (s : ι) : AEStronglyMeasurable (fun ω => w (X s ω)) μ :=
    (hw.measurable.comp_aemeasurable (hX s)).aestronglyMeasurable
  have hNorm (s : ι) : ∀ᵐ ω ∂μ, ‖w (X s ω)‖ ≤ W :=
    ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hW (X s ω))
  have hf (s : ι) : Integrable (f s) μ := ((hV s).sub (hV t)).mul_bdd (hMeas s) (hNorm s)
  have hg (s : ι) : Integrable (g s) μ := (hV t).mul_bdd (hMeas s) (hNorm s)
  have hLimitF : Tendsto (fun s => ∫ ω, f s ω ∂μ) (𝓝 t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun s => W * ∫ ω, |V s ω - V t ω| ∂μ) tendsto_const_nhds ?_
      (fun _ => norm_nonneg _) (fun s => ?_)
    · simpa only [mul_zero] using (hDV t).const_mul W
    · have hD : Integrable (fun ω => W * |V s ω - V t ω|) μ :=
        (((hV s).sub (hV t)).abs).const_mul W
      change ‖∫ ω, f s ω ∂μ‖ ≤ W * ∫ ω, |V s ω - V t ω| ∂μ
      rw [← integral_const_mul]
      apply (norm_integral_le_integral_norm (f s)).trans
      apply integral_mono_ae (hf s).norm hD
      exact ae_of_all _ (fun ω => by
        dsimp only [f]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm W]
        exact mul_le_mul_of_nonneg_left (hW (X s ω)) (abs_nonneg _))
  have hLimitG : Tendsto (fun s => ∫ ω, g s ω ∂μ) (𝓝 t) (𝓝 (∫ ω, g t ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => W * |V t ω|)
    · exact Eventually.of_forall (fun s => (hg s).aestronglyMeasurable)
    · exact Eventually.of_forall (fun s => ae_of_all _ (fun ω => by
        dsimp only [g]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm W]
        exact mul_le_mul_of_nonneg_left (hW (X s ω)) (abs_nonneg _)))
    · exact (hV t).abs.const_mul W
    · exact hXC.mono (fun ω h => (hw.continuousAt.tendsto.comp h.continuousAt.tendsto).const_mul _)
  have hEq (s : ι) : varianceClockOccupation μ (V s) (X s) w =
      (∫ ω, f s ω ∂μ) + ∫ ω, g s ω ∂μ := by
    rw [← integral_add (hf s) (hg s)]
    apply integral_congr_ae
    exact ae_of_all _ (fun ω => by dsimp only [f,g]; ring)
  change Tendsto (fun s => varianceClockOccupation μ (V s) (X s) w) (𝓝 t) _
  simp only [hEq, f, sub_self, zero_mul, integral_zero, zero_add]
  simpa only [zero_add] using hLimitF.add hLimitG

/-- Weighting the log-spot difference by the factor costs the product
of the two quadratic norms. This transfers each causal path coupling
bound to the calibration moment. -/
theorem abs_varianceClockOccupation_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V X Z : Ω → ℝ} {w : ℝ → ℝ} {W L : ℝ}
    (hV : Integrable V μ) (hV₂ : MemLp V 2 μ)
    (hX : AEMeasurable X μ) (hZ : AEMeasurable Z μ)
    (hD₂ : MemLp (fun ω => X ω - Z ω) 2 μ)
    (hw : Measurable w) (hW : ∀ z, |w z| ≤ W)
    (hLip : ∀ x z, |w x - w z| ≤ L * |x-z|) :
    |varianceClockOccupation μ V X w - varianceClockOccupation μ V Z w| ≤
      L * Real.sqrt (∫ ω, (V ω)^2 ∂μ) *
        Real.sqrt (∫ ω, (X ω - Z ω)^2 ∂μ) := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (hLip 1 0)
  have hI (U : Ω → ℝ) (hU : AEMeasurable U μ) :
      Integrable (fun ω => V ω * w (U ω)) μ :=
    hV.mul_bdd (hw.comp_aemeasurable hU).aestronglyMeasurable
      (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hW (U ω)))
  have hVabs : MemLp (fun ω => |V ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hV₂.norm
  have hDabs : MemLp (fun ω => |X ω - Z ω|) 2 μ := by
    simpa only [Real.norm_eq_abs] using hD₂.norm
  have h2 : (2 : ℝ≥0∞).HolderTriple 2 1 := by infer_instance
  have hVD := hVabs.integrable_mul hDabs
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two (ae_of_all _ (fun ω => abs_nonneg (V ω)))
    (ae_of_all _ (fun ω => abs_nonneg (X ω - Z ω)))
    (by simpa using hVabs) (by simpa using hDabs)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hHolder
  unfold varianceClockOccupation
  rw [← integral_sub (hI X hX) (hI Z hZ)]
  calc
    _ ≤ ∫ ω, |V ω * w (X ω) - V ω * w (Z ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, L * (|V ω| * |X ω - Z ω|) ∂μ := by
      apply integral_mono_ae ((hI X hX).sub (hI Z hZ)).abs (hVD.const_mul L)
      apply ae_of_all
      intro ω
      change |V ω * w (X ω) - V ω * w (Z ω)| ≤ L * (|V ω| * |X ω - Z ω|)
      rw [← mul_sub, abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hLip (X ω) (Z ω)) (abs_nonneg _)
    _ = L * (∫ ω, |V ω| * |X ω - Z ω| ∂μ) := integral_const_mul L _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hHolder hL

end DufetelleMath.MathematicalFinance
