import DufetelleMath.MathematicalFinance.RelativeCalibrationFlux
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Weighted fibre averages on essentially bounded perturbations. -/

open MeasureTheory
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance.RelativeFlux

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite ν]

private theorem ae_norm_le_lpTop_norm {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    (f : Lp ℝ ∞ m) : ∀ᵐ z ∂m, ‖f z‖ ≤ ‖f‖ := by
  have h := enorm_ae_le_eLpNormEssSup f m
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), ← Lp.enorm_def] at h
  exact h.mono fun _ hz => enorm_le_iff_norm_le.mp hz

/-- The normalized average over the factor coordinate, lifted to the product. -/
noncomputable def liftedMean (w g : X × Y → ℝ) (z : X × Y) : ℝ :=
  mean ν (fun y => w (z.1, y)) (fun y => g (z.1, y))

private theorem boundedMean_abs_le {w : X × Y → ℝ}
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z)
    (f : Lp ℝ ∞ (μ.prod ν)) : ∀ᵐ z ∂μ.prod ν, |liftedMean (ν := ν) w f z| ≤ ‖f‖ := by
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun x =>
    |mean ν (fun y => w (x, y)) (fun y => f (x, y))| ≤ ‖f‖) ?_
  filter_upwards [hwInt, Measure.ae_ae_of_ae_prod hn, (Lp.aestronglyMeasurable f).prodMk_left,
    Measure.ae_ae_of_ae_prod (ae_norm_le_lpTop_norm f)] with x hwx hnx hfx hb
  by_cases hpos : 0 < ∫ y, w (x, y) ∂ν
  · exact abs_mean_le ν hwx hnx hpos hfx (by simpa only [Real.norm_eq_abs] using hb)
  · have hzero := le_antisymm (not_lt.mp hpos) (integral_nonneg_of_ae hnx)
    simp [mean, hzero]

private theorem boundedMean_memLp {w : X × Y → ℝ} (hw : AEStronglyMeasurable w (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z)
    (f : Lp ℝ ∞ (μ.prod ν)) : MemLp (liftedMean (ν := ν) w f) ∞ (μ.prod ν) :=
  memLp_top_of_bound (((hw.mul (Lp.aestronglyMeasurable f)).integral_prod_right').div₀
    hw.integral_prod_right').comp_fst ‖f‖ (by
    simpa only [Real.norm_eq_abs] using boundedMean_abs_le hwInt hn f)

private theorem boundedMean_add {w : X × Y → ℝ}
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν) (f g : Lp ℝ ∞ (μ.prod ν)) :
    liftedMean (ν := ν) w (⇑(f + g : Lp ℝ ∞ (μ.prod ν))) =ᵐ[μ.prod ν] liftedMean (ν := ν) w f + liftedMean (ν := ν) w g := by
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun x =>
    mean ν (fun y => w (x, y)) (fun y => (f + g : Lp ℝ ∞ (μ.prod ν)) (x, y)) =
      mean ν (fun y => w (x, y)) (fun y => f (x, y)) + mean ν (fun y => w (x, y)) (fun y => g (x, y))) ?_
  filter_upwards [hwInt, Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g),
    (Lp.aestronglyMeasurable f).prodMk_left, (Lp.aestronglyMeasurable g).prodMk_left,
    Measure.ae_ae_of_ae_prod (ae_norm_le_lpTop_norm f),
    Measure.ae_ae_of_ae_prod (ae_norm_le_lpTop_norm g)] with x hwx hfg hfx hgx hfb hgb
  unfold mean
  rw [← add_div, ← integral_add (hwx.mul_bdd hfx hfb) (hwx.mul_bdd hgx hgb)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy, Pi.add_apply, mul_add]

private theorem boundedMean_smul {w : X × Y → ℝ} (c : ℝ) (f : Lp ℝ ∞ (μ.prod ν)) :
    liftedMean (ν := ν) w (⇑(c • f : Lp ℝ ∞ (μ.prod ν))) =ᵐ[μ.prod ν] c • liftedMean (ν := ν) w f := by
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun x =>
    mean ν (fun y => w (x, y)) (fun y => (c • f : Lp ℝ ∞ (μ.prod ν)) (x, y)) =
      c * mean ν (fun y => w (x, y)) (fun y => f (x, y))) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f)] with x hc
  unfold mean
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hc] with y hy
  rw [hy]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem boundedMean_norm_le {w : X × Y → ℝ} (hw : AEStronglyMeasurable w (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z)
    (f : Lp ℝ ∞ (μ.prod ν)) :
    ‖(boundedMean_memLp hw hwInt hn f).toLp (liftedMean (ν := ν) w f)‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top (boundedMean_memLp hw hwInt hn f).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg f)
    (eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using boundedMean_abs_le hwInt hn f))

/-- Taking a normalized fibre mean is a contraction on essentially bounded
perturbations, even when the reference moment has no positive lower bound. -/
noncomputable def boundedFibreMean {w : X × Y → ℝ} (hw : AEStronglyMeasurable w (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z) :
    Lp ℝ ∞ (μ.prod ν) →L[ℝ] Lp ℝ ∞ (μ.prod ν) := by
  let hmem := boundedMean_memLp hw hwInt hn
  let F : Lp ℝ ∞ (μ.prod ν) →ₗ[ℝ] Lp ℝ ∞ (μ.prod ν) :=
    { toFun := fun f => (hmem f).toLp (liftedMean (ν := ν) w f)
      map_add' := fun f g => by
        apply Lp.ext
        refine (hmem (f + g)).coeFn_toLp.trans ((boundedMean_add hwInt f g).trans ?_)
        exact (((hmem f).coeFn_toLp.add (hmem g).coeFn_toLp).symm).trans (Lp.coeFn_add _ _).symm
      map_smul' := fun c f => by
        apply Lp.ext
        refine (hmem (c • f)).coeFn_toLp.trans ((boundedMean_smul c f).trans ?_)
        exact (((hmem f).coeFn_toLp.const_smul c).symm).trans (Lp.coeFn_smul _ _).symm }
  exact F.mkContinuous 1 fun f => by
    rw [one_mul]
    exact boundedMean_norm_le hw hwInt hn f

/-- The normalized fibre mean has operator norm at most one. -/
theorem norm_boundedFibreMean_le {w : X × Y → ℝ} (hw : AEStronglyMeasurable w (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z) :
    ‖boundedFibreMean hw hwInt hn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact boundedMean_norm_le hw hwInt hn f

/-- The continuous linear mean uses the actual normalized fibre integral. -/
theorem boundedFibreMean_ae {w : X × Y → ℝ} (hw : AEStronglyMeasurable w (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν) (hn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z)
    (f : Lp ℝ ∞ (μ.prod ν)) : (boundedFibreMean hw hwInt hn f : X × Y → ℝ) =ᵐ[μ.prod ν]
      liftedMean (ν := ν) w f := (boundedMean_memLp hw hwInt hn f).coeFn_toLp

end DufetelleMath.MathematicalFinance.RelativeFlux
