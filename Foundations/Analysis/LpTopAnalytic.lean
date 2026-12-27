/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory Filter
open scoped ENNReal Topology

namespace DufetelleMath.Analysis

/-- The inverse of an analytic map with an invertible strict derivative has a
power series in the Banach-space neighborhood given by the inverse theorem. -/
theorem analyticAt_localInverse_of_strict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] {f : E → F} {x : E}
    {d : E ≃L[ℝ] F} (ha : AnalyticAt ℝ f x)
    (hd : HasStrictFDerivAt f (d : E →L[ℝ] F) x) :
    AnalyticAt ℝ (hd.localInverse f d x) (f x) := by
  obtain ⟨p, hp⟩ := ha
  let P := hd.toOpenPartialHomeomorph f
  have hx : x ∈ P.source := hd.mem_toOpenPartialHomeomorph_source
  apply (P.hasFPowerSeriesAt_symm hx hp (i := d) ?_).analyticAt
  apply (continuousMultilinearCurryFin1 ℝ E F).injective
  exact hp.hasFDerivAt.unique hd.hasFDerivAt

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)

/-- Pointwise multiplication of essentially bounded real functions. -/
noncomputable def mulLpTop : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ ∞ ∞

theorem mulLpTop_ae (f g : Lp ℝ ∞ μ) :
    (mulLpTop μ f g : Z → ℝ) =ᵐ[μ] fun x => f x * g x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g

noncomputable def oneLpTop : Lp ℝ ∞ μ :=
  (memLp_top_of_bound aestronglyMeasurable_const 1 (Filter.Eventually.of_forall fun _ => norm_one.le)).toLp
    (fun _ => 1)

theorem oneLpTop_ae : (oneLpTop μ : Z → ℝ) =ᵐ[μ] fun _ => 1 := MemLp.coeFn_toLp _

theorem one_mulLpTop (f : Lp ℝ ∞ μ) : mulLpTop μ (oneLpTop μ) f = f := by
  apply Lp.ext
  filter_upwards [mulLpTop_ae μ (oneLpTop μ) f, oneLpTop_ae μ] with x hx h1
  rw [hx, h1, one_mul]

theorem mulLpTop_one (f : Lp ℝ ∞ μ) : mulLpTop μ f (oneLpTop μ) = f := by
  apply Lp.ext
  filter_upwards [mulLpTop_ae μ f (oneLpTop μ), oneLpTop_ae μ] with x hx h1
  rw [hx, h1, mul_one]

theorem ae_norm_le_norm_LpTop (f : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have h := enorm_ae_le_eLpNormEssSup f μ
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), ← Lp.enorm_def] at h
  exact h.mono fun _ hx => enorm_le_iff_norm_le.mp hx

private theorem sqrtLpTop_mem (f : Lp ℝ ∞ μ) : MemLp (fun x => √(f x)) ∞ μ :=
  memLp_top_of_bound (Real.continuous_sqrt.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (√‖f‖) ((ae_norm_le_norm_LpTop μ f).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hx)))

/-- The nonnegative pointwise square root, interpreted in the space of bounded classes. -/
noncomputable def sqrtLpTop (f : Lp ℝ ∞ μ) : Lp ℝ ∞ μ := (sqrtLpTop_mem μ f).toLp _

theorem sqrtLpTop_ae (f : Lp ℝ ∞ μ) :
    (sqrtLpTop μ f : Z → ℝ) =ᵐ[μ] fun x => √(f x) := (sqrtLpTop_mem μ f).coeFn_toLp

private theorem sqrtLpTop_analyticAndDeriv :
    AnalyticAt ℝ (sqrtLpTop μ) (oneLpTop μ) ∧
      HasStrictFDerivAt (sqrtLpTop μ) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ ∞ μ)) (oneLpTop μ) := by
  let E := Lp ℝ ∞ μ
  let o := oneLpTop μ
  let square (f : E) := mulLpTop μ f f
  let D : E ≃L[ℝ] E :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E 2 (by norm_num)
      continuous_toFun := continuous_const_smul (2 : ℝ)
      continuous_invFun := continuous_const_smul (2 : ℝ)⁻¹ }
  have hsquare : square o = o := one_mulLpTop μ o
  have ha : AnalyticAt ℝ square o := by
    let diagonal := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
    exact AnalyticAt.comp (f := (diagonal : E → E × E))
      ((mulLpTop μ).analyticAt_bilinear (o, o)) (diagonal.analyticAt o)
  have hd : HasStrictFDerivAt square (D : E →L[ℝ] E) o := by
    convert (mulLpTop μ).hasStrictFDerivAt_of_bilinear (hasStrictFDerivAt_id o) (hasStrictFDerivAt_id o) using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro x
    change (2 : ℝ) • x = mulLpTop μ o x + mulLpTop μ x o
    rw [one_mulLpTop, mulLpTop_one, two_smul]
  have hleft : ∀ᶠ f in 𝓝 o, sqrtLpTop μ (square f) = f := by
    filter_upwards [Metric.ball_mem_nhds o (show (0 : ℝ) < 1 by norm_num)] with f hf
    have hb : ‖f - o‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm_sub] using hf
    apply Lp.ext
    filter_upwards [sqrtLpTop_ae μ (square f), mulLpTop_ae μ f f,
      ae_norm_le_norm_LpTop μ (f - o), Lp.coeFn_sub f o, oneLpTop_ae μ] with x hx hsq hn hsub h1
    rw [hx, show square f x = f x * f x from hsq, ← pow_two]
    rw [hsub, Pi.sub_apply, show o x = 1 from h1, Real.norm_eq_abs] at hn
    exact Real.sqrt_sq (by linarith [(abs_le.mp hn).1])
  change AnalyticAt ℝ (sqrtLpTop μ) o ∧
    HasStrictFDerivAt (sqrtLpTop μ) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) o
  rw [← hsquare]
  have h : sqrtLpTop μ =ᶠ[𝓝 (square o)] hd.localInverse square D o := hd.localInverse_unique hleft
  refine ⟨(analyticAt_localInverse_of_strict ha hd).congr h.symm,
    (hd.to_localInverse.congr_of_eventuallyEq h.symm).congr_fderiv ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change D.toLinearEquiv.symm x = (1 / 2 : ℝ) • x
  simp [D, LinearEquiv.smulOfNeZero_symm_apply, one_div, Units.smul_def, Units.val_inv_eq_inv_val]

/-- The pointwise square root is real analytic near the constant one in `L∞`. -/
theorem analyticAt_sqrtLpTop_one : AnalyticAt ℝ (sqrtLpTop μ) (oneLpTop μ) :=
  (sqrtLpTop_analyticAndDeriv μ).1

/-- At the constant one, the square root has differential of multiplication by one half. -/
theorem hasFDerivAt_sqrtLpTop_one :
    HasFDerivAt (sqrtLpTop μ) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ ∞ μ)) (oneLpTop μ) :=
  (sqrtLpTop_analyticAndDeriv μ).2.hasFDerivAt

@[simp] theorem sqrtLpTop_one : sqrtLpTop μ (oneLpTop μ) = oneLpTop μ := by
  apply Lp.ext
  filter_upwards [sqrtLpTop_ae μ (oneLpTop μ), oneLpTop_ae μ] with x hx h1
  rw [hx, h1, Real.sqrt_one]

/-- Bounded multiplier inversion applied to the constant one. -/
noncomputable def invOneAddLpTop (f : Lp ℝ ∞ μ) : Lp ℝ ∞ μ :=
  Ring.inverse (1 + mulLpTop μ f) (oneLpTop μ)

/-- The pointwise reciprocal of `1 + f` is analytic near zero in `L∞`. -/
theorem analyticAt_invOneAddLpTop_zero : AnalyticAt ℝ (invOneAddLpTop μ) 0 := by
  let E := Lp ℝ ∞ μ
  have hmul := (mulLpTop μ).analyticAt 0
  have hfun : AnalyticAt ℝ (fun f : E => (1 : E →L[ℝ] E) + mulLpTop μ f) 0 :=
    analyticAt_const.add hmul
  have hInv : AnalyticAt ℝ (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (1 + mulLpTop μ 0) := by
    simp only [map_zero, add_zero]
    exact analyticAt_inverse (1 : (E →L[ℝ] E)ˣ)
  have hcomp : AnalyticAt ℝ (fun f : E => Ring.inverse (1 + mulLpTop μ f)) 0 :=
    AnalyticAt.comp (f := fun f : E => 1 + mulLpTop μ f) hInv hfun
  exact ((ContinuousLinearMap.apply ℝ E (oneLpTop μ)).analyticAt _).comp hcomp

@[simp] theorem invOneAddLpTop_zero : invOneAddLpTop μ 0 = oneLpTop μ := by
  simp [invOneAddLpTop, Ring.inverse_one, one_apply_eq_self]

private theorem hasFDerivAt_ringInverse_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [HasSummableGeomSeries A] : HasFDerivAt (Ring.inverse : A → A) (-ContinuousLinearMap.id ℝ A) 1 := by
  have h := (hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ)).hasFDerivAt
  have he : ContinuousLinearMap.mulLeftRight ℝ A 1 1 = ContinuousLinearMap.id ℝ A := by
    apply ContinuousLinearMap.ext
    intro x
    simp [ContinuousLinearMap.mulLeftRight_apply]
  simpa [he] using h

/-- At zero, the differential of the reciprocal of `1 + f` is minus the identity. -/
theorem hasFDerivAt_invOneAddLpTop_zero :
    HasFDerivAt (invOneAddLpTop μ) (-ContinuousLinearMap.id ℝ (Lp ℝ ∞ μ)) 0 := by
  let E := Lp ℝ ∞ μ
  let F (f : E) : E →L[ℝ] E := 1 + mulLpTop μ f
  have hF : HasFDerivAt F (mulLpTop μ) 0 := (mulLpTop μ).hasFDerivAt.const_add (1 : E →L[ℝ] E)
  have hInv : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (-ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (F 0) := by
    simpa [F] using (hasFDerivAt_ringInverse_one (A := E →L[ℝ] E))
  have heval := (ContinuousLinearMap.apply ℝ E (oneLpTop μ)).hasFDerivAt.comp 0 (hInv.comp 0 hF)
  refine heval.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change -mulLpTop μ x (oneLpTop μ) = -x
  rw [mulLpTop_one]

/-- The analytic bounded inverse agrees with the pointwise reciprocal wherever
`f` lies in the open unit ball. -/
theorem invOneAddLpTop_ae (f : Lp ℝ ∞ μ) (hf : ‖f‖ < 1) :
    (invOneAddLpTop μ f : Z → ℝ) =ᵐ[μ] fun x => (1 + f x)⁻¹ := by
  let E := Lp ℝ ∞ μ
  let inv := invOneAddLpTop μ f
  have hmul : ‖mulLpTop μ‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le _).trans
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have hb : ‖-(mulLpTop μ f)‖ < 1 := by
    rw [norm_neg]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (norm_nonneg f))).trans_lt hf
  have hunit : IsUnit ((1 : E →L[ℝ] E) + mulLpTop μ f) := by
    have h := (Units.oneSub (-(mulLpTop μ f)) hb).isUnit
    change IsUnit (1 - (-(mulLpTop μ f))) at h
    simpa only [sub_neg_eq_add] using h
  have hc := congrArg (fun A : E →L[ℝ] E => A (oneLpTop μ)) (Ring.mul_inverse_cancel _ hunit)
  have hprod : inv + mulLpTop μ f inv = oneLpTop μ := by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply,
      one_apply_eq_self, inv, invOneAddLpTop] using hc
  filter_upwards [Lp.coeFn_add inv (mulLpTop μ f inv), mulLpTop_ae μ f inv,
    oneLpTop_ae μ, ae_norm_le_norm_LpTop μ f] with x hx hm h1 hn
  rw [hprod, h1, Pi.add_apply, hm] at hx
  rw [Real.norm_eq_abs] at hn
  have hden : 0 < 1 + f x := by linarith [(abs_le.mp hn).1]
  change inv x = _
  rw [← one_div]
  exact (eq_div_iff hden.ne').mpr (by nlinarith only [hx])

end DufetelleMath.Analysis
