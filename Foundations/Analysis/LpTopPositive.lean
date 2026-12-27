/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpTopAnalytic

/-! Positive real multipliers and the square root on L∞. -/

open MeasureTheory Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)

private theorem memLp_reciprocal_of_pos (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) :
    MemLp (fun x => (f x)⁻¹) ∞ μ := by
  refine memLp_top_of_bound (Lp.aestronglyMeasurable f).aemeasurable.inv.aestronglyMeasurable l⁻¹ ?_
  filter_upwards [hf] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hl.trans_le hx))]
  exact (inv_le_inv₀ (hl.trans_le hx) hl).mpr hx

/-- Reciprocal of an essentially bounded real field with positive
essential lower bound. -/
noncomputable def positiveInvLpTop (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) : Lp ℝ ∞ μ :=
  (memLp_reciprocal_of_pos μ f hl hf).toLp _

theorem positiveInvLpTop_ae (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) :
    (positiveInvLpTop μ f hl hf : Z → ℝ) =ᵐ[μ] fun x => (f x)⁻¹ :=
  (memLp_reciprocal_of_pos μ f hl hf).coeFn_toLp

theorem norm_positiveInvLpTop_le [IsFiniteMeasure μ] (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) :
    ‖positiveInvLpTop μ f hl hf‖ ≤ l⁻¹ := by
  have he : ∀ᵐ x ∂μ, ‖(positiveInvLpTop μ f hl hf) x‖ ≤ l⁻¹ := by
    filter_upwards [positiveInvLpTop_ae μ f hl hf, hf] with x hx hfx
    rw [hx, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hl.trans_le hfx))]
    exact (inv_le_inv₀ (hl.trans_le hfx) hl).mpr hfx
  simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using
    Lp.norm_le_of_ae_bound (inv_pos.mpr hl).le he

private theorem mul_positiveInvLpTop (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) :
    mulLpTop μ f (positiveInvLpTop μ f hl hf) = oneLpTop μ := by
  apply Lp.ext
  filter_upwards [mulLpTop_ae μ f (positiveInvLpTop μ f hl hf),
    positiveInvLpTop_ae μ f hl hf, oneLpTop_ae μ, hf] with x hx hInv hOne hPos
  rw [hx, hInv, hOne, mul_inv_cancel₀ (hl.trans_le hPos).ne']

/-- The two multiplier operators are actual inverses. -/
theorem mulLpTop_positiveInv_inverse (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) :
    mulLpTop μ f * mulLpTop μ (positiveInvLpTop μ f hl hf) = 1 ∧
      mulLpTop μ (positiveInvLpTop μ f hl hf) * mulLpTop μ f = 1 := by
  let G := positiveInvLpTop μ f hl hf
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    have h := mulLpTop_ae μ f (mulLpTop μ G x)
    refine Lp.ext ?_
    filter_upwards [h, mulLpTop_ae μ G x, positiveInvLpTop_ae μ f hl hf, hf] with z hz hm hInv hPos
    change (mulLpTop μ f (mulLpTop μ G x)) z = x z
    rw [hz, hm, show G z = (f z)⁻¹ from hInv, ← mul_assoc, mul_inv_cancel₀ (hl.trans_le hPos).ne', one_mul]
  · apply ContinuousLinearMap.ext
    intro x
    have h := mulLpTop_ae μ G (mulLpTop μ f x)
    refine Lp.ext ?_
    filter_upwards [h, mulLpTop_ae μ f x, positiveInvLpTop_ae μ f hl hf, hf] with z hz hm hInv hPos
    change (mulLpTop μ G (mulLpTop μ f x)) z = x z
    rw [hz, hm, show G z = (f z)⁻¹ from hInv, ← mul_assoc, inv_mul_cancel₀ (hl.trans_le hPos).ne', one_mul]

theorem norm_mulLpTop_apply_le (f : Lp ℝ ∞ μ) : ‖mulLpTop μ f‖ ≤ ‖f‖ := by
  have hmul : ‖mulLpTop μ‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le _).trans
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (norm_nonneg f))

/-- The derivative of the positive square-root map. -/
noncomputable def sqrtDerivativeLpTop (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ :=
  mulLpTop μ (sqrtLpTop μ f) * ((1/2:ℝ) • mulLpTop μ (positiveInvLpTop μ f hl hf))

theorem sqrtDerivativeLpTop_ae (f h : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) :
    (sqrtDerivativeLpTop μ f hl hf h : Z → ℝ) =ᵐ[μ] fun x => h x / (2 * Real.sqrt (f x)) := by
  let G := positiveInvLpTop μ f hl hf
  let Y := mulLpTop μ G h
  have hZ := mulLpTop_ae μ (sqrtLpTop μ f) ((1/2:ℝ) • Y)
  filter_upwards [hZ, sqrtLpTop_ae μ f, Lp.coeFn_smul (1/2:ℝ) Y, mulLpTop_ae μ G h,
    positiveInvLpTop_ae μ f hl hf, hf] with x hx hs hm hy hg hf₀
  change (mulLpTop μ (sqrtLpTop μ f) ((1/2:ℝ) • Y)) x = _
  rw [hx, hs, show ((1/2:ℝ) • Y) x = (1/2:ℝ) * Y x from hm, show Y x = G x * h x from hy,
    show G x = (f x)⁻¹ from hg]
  have hfx := hl.trans_le hf₀
  have hS := Real.sqrt_pos.mpr hfx
  have hSq := Real.sq_sqrt hfx.le
  generalize Real.sqrt (f x) = r at hSq hS ⊢
  rw [← hSq]
  field_simp [hS.ne']

/-- The square-root map is analytic at any positive bounded class and
its differential is the positive pointwise multiplier. -/
theorem analyticAnd_hasFDerivAt_sqrtLpTop_pos (f : Lp ℝ ∞ μ)
    {l : ℝ} (hl : 0 < l) (hf : ∀ᵐ x ∂μ, l ≤ f x) :
    AnalyticAt ℝ (sqrtLpTop μ) f ∧ HasFDerivAt (sqrtLpTop μ) (sqrtDerivativeLpTop μ f hl hf) f := by
  let G := positiveInvLpTop μ f hl hf
  let A := mulLpTop μ G
  let B := mulLpTop μ (sqrtLpTop μ f)
  have he (v : Lp ℝ ∞ μ) : sqrtLpTop μ v = B (sqrtLpTop μ (A v)) := by
    apply Lp.ext
    filter_upwards [sqrtLpTop_ae μ v, mulLpTop_ae μ (sqrtLpTop μ f) (sqrtLpTop μ (A v)),
      sqrtLpTop_ae μ f, sqrtLpTop_ae μ (A v), mulLpTop_ae μ G v,
      positiveInvLpTop_ae μ f hl hf, hf] with x hx hp hs hy ha hg hPos
    have hfx := hl.trans_le hPos
    rw [hx, show B (sqrtLpTop μ (A v)) x = sqrtLpTop μ f x * sqrtLpTop μ (A v) x from hp,
      hs, hy, show A v x = G x * v x from ha, show G x = (f x)⁻¹ from hg, ← Real.sqrt_mul hfx.le,
      ← mul_assoc, mul_inv_cancel₀ hfx.ne', one_mul]
  have hAf : A f = oneLpTop μ := by
    apply Lp.ext
    filter_upwards [mulLpTop_ae μ G f, positiveInvLpTop_ae μ f hl hf,
      oneLpTop_ae μ, hf] with x hx hi hOne hPos
    rw [show A f x = G x * f x from hx, show G x = (f x)⁻¹ from hi, hOne, inv_mul_cancel₀ (hl.trans_le hPos).ne']
  have hEv : sqrtLpTop μ = fun v => B (sqrtLpTop μ (A v)) := funext he
  rw [hEv]
  refine ⟨?_, ?_⟩
  · have ha : AnalyticAt ℝ (sqrtLpTop μ) (A f) := hAf ▸ analyticAt_sqrtLpTop_one μ
    exact (B.analyticAt _).comp (ha.comp (A.analyticAt f))
  · have hS : HasFDerivAt (sqrtLpTop μ) ((1/2:ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ ∞ μ)) (A f) :=
      hAf ▸ hasFDerivAt_sqrtLpTop_one μ
    refine (B.hasFDerivAt.comp f (hS.comp f A.hasFDerivAt)).congr_fderiv ?_
    ext x
    simp [sqrtDerivativeLpTop, A, B, G, mul_apply_eq_comp]

end DufetelleMath.Analysis
