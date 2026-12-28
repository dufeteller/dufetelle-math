/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CausalVarianceCurve
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Occupation moments for the finite-contrast variance clock. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal Interval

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

/-- A family of continuous spot paths with the causal quadratic
coupling budget admits one positive calibrated height on the entire
horizon. Continuity and the positive occupation floor follow from
the factor and profile hypotheses. -/
theorem existsUnique_varianceClock_calibration_of_coupling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ))
    (V : Icc (0 : ℝ) T → Ω → ℝ)
    (X : C(Icc (0 : ℝ) T, ℝ) → Icc (0 : ℝ) T → Ω → ℝ) (w : ℝ → ℝ)
    {gmin gmax mmin mmax wmin wmax v₂ L K : ℝ}
    (hg₀ : 0 < gmin) (hm₀ : 0 < mmin) (hw₀ : 0 < wmin)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hg : ∀ t, g t ∈ Icc gmin gmax)
    (hV : ∀ t, Integrable (V t) μ)
    (hV₀ : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ V t ω)
    (hMean : ∀ t, (∫ ω, V t ω ∂μ) ∈ Icc mmin mmax)
    (hV₂ : ∀ t, MemLp (V t) 2 μ ∧ Real.sqrt (∫ ω, (V t ω)^2 ∂μ) ≤ v₂)
    (hDV : ∀ t, Tendsto (fun s => ∫ ω, |V s ω - V t ω| ∂μ) (𝓝 t) (𝓝 0))
    (hX : ∀ u t, AEMeasurable (X u t) μ)
    (hXC : ∀ u, ∀ᵐ ω ∂μ, Continuous (fun t => X u t ω))
    (hw : Continuous w) (hW : ∀ z, w z ∈ Icc wmin wmax)
    (hLip : ∀ x z, |w x - w z| ≤ L*|x-z|)
    (hCoupling : ∀ u v : C(Icc (0 : ℝ) T, ℝ),
      (∀ t, u t ∈ Icc (Real.sqrt (gmin/(wmax*mmax))) (Real.sqrt (gmax/(wmin*mmin)))) →
      (∀ t, v t ∈ Icc (Real.sqrt (gmin/(wmax*mmax))) (Real.sqrt (gmax/(wmin*mmin)))) →
      ∀ t : Icc (0 : ℝ) T,
        MemLp (fun ω => X u t ω-X v t ω) 2 μ ∧
        Real.sqrt (∫ ω, (X u t ω-X v t ω)^2 ∂μ) ≤ K*
          Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2)) :
    ∃! u : C(Icc (0 : ℝ) T, ℝ), (∀ t, 0 < u t) ∧
      ∀ t, (u t)^2 * varianceClockOccupation μ (V t) (X u t) w = g t := by
  let start : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hmLe : mmin ≤ mmax := (hMean start).1.trans (hMean start).2
  have hwLe : wmin ≤ wmax := (hW 0).1.trans (hW 0).2
  have hWM : 0 ≤ wmax := hw₀.le.trans hwLe
  have hVM : 0 ≤ v₂ := (Real.sqrt_nonneg _).trans (hV₂ start).2
  have hAbs (x : ℝ) : |w x| ≤ wmax := by
    rw [abs_of_nonneg (hw₀.le.trans (hW x).1)]
    exact (hW x).2
  let M (u : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t => varianceClockOccupation μ (V t) (X u t) w,
      continuous_varianceClockOccupation hV hDV (hX u) (hXC u) hw hAbs⟩
  have hM (u : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) : M u t ∈
      Icc (wmin*mmin) (wmax*mmax) := by
    have hBand := varianceClockOccupation_mem_Icc hw₀.le (hV t) (hV₀ t) (hX u t) hw.measurable hW
    exact ⟨(mul_le_mul_of_nonneg_left (hMean t).1 hw₀.le).trans hBand.1,
      hBand.2.trans (mul_le_mul_of_nonneg_left (hMean t).2 hWM)⟩
  have hCausal (u v : C(Icc (0 : ℝ) T, ℝ))
      (hu : ∀ t, u t ∈ Icc (Real.sqrt (gmin/(wmax*mmax))) (Real.sqrt (gmax/(wmin*mmin))))
      (hv : ∀ t, v t ∈ Icc (Real.sqrt (gmin/(wmax*mmax))) (Real.sqrt (gmax/(wmin*mmin))))
      (t : Icc (0 : ℝ) T) :
      |M u t - M v t| ≤ (L*v₂*K) *
        Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (u (projIcc 0 T hT s)-v (projIcc 0 T hT s))^2) := by
    obtain ⟨hD, hD₂⟩ := hCoupling u v hu hv t
    have hOcc := abs_varianceClockOccupation_sub_le (hV t) (hV₂ t).1 (hX u t) (hX v t)
      hD hw.measurable hAbs hLip
    apply hOcc.trans
    rw [mul_assoc (L*v₂) K]
    apply mul_le_mul
      (mul_le_mul_of_nonneg_left (hV₂ t).2 hL) hD₂ (Real.sqrt_nonneg _) (by positivity)
  exact existsUnique_weightedVarianceCurve_calibration hT g M hg₀ (mul_pos hw₀ hm₀)
    (mul_le_mul hwLe hmLe hm₀.le hWM) (by positivity) hg (fun u _ t => hM u t) hCausal

end DufetelleMath.MathematicalFinance
