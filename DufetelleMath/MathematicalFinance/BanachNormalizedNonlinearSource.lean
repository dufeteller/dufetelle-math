/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BanachBinomial
import Mathlib.Analysis.Analytic.Constructions

/-! The four-term recalibration source over a real or complex Banach algebra. -/

open Metric
open scoped ENNReal Ring

namespace DufetelleMath.MathematicalFinance.BanachLSV

variable {𝕂 A V : Type*} [RCLike 𝕂] [NormedCommRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace 𝕂 V]

/-- The binomial square root at the unit. -/
noncomputable def sqrtOneAdd (x : A) : A :=
  (Analysis.banachBinomialSeries 𝕂 A ((1 : ℝ) / 2)).sum x

/-- The binomial inverse square root at the unit. -/
noncomputable def invSqrtOneAdd (x : A) : A :=
  (Analysis.banachBinomialSeries 𝕂 A (-(1 : ℝ) / 2)).sum x

private theorem fractionalPowers_norm_le (x : A) (hx : ‖x‖ ≤ 1 / 2) :
    ‖sqrtOneAdd (𝕂 := 𝕂) x‖ ≤ ‖(1 : A)‖ + 2 ∧
      ‖invSqrtOneAdd (𝕂 := 𝕂) x‖ ≤ ‖(1 : A)‖ + 2 :=
  ⟨Analysis.norm_binomialSeries_sum_le_of_norm_le_half 𝕂 A _ (by norm_num) x hx,
    Analysis.norm_binomialSeries_sum_le_of_norm_le_half 𝕂 A _ (by norm_num) x hx⟩

/-- The factorized coefficients of the source under the
relative perturbations of local variance, factor variance, marginal
density and marginal moment, in that order. -/
noncomputable def normalizedPriceCoefficients (c sqrtc : A)
    (x : Fin 4 → A) : A × A :=
  (c * ((1 + x 0) * (1 + x 1) * (1 + x 2) * (1 + x 3)⁻¹ʳ),
    sqrtc * (sqrtOneAdd (𝕂 := 𝕂) (x 0) * sqrtOneAdd (𝕂 := 𝕂) (x 1) *
      sqrtOneAdd (𝕂 := 𝕂) (x 2) * invSqrtOneAdd (𝕂 := 𝕂) (x 3)))

/-- The four terms of the nonlinear spatial source in
equation (1), with the price coefficients in normalized form. -/
noncomputable def normalizedNonlinearSource (D : Fin 4 → A →L[𝕂] V)
    (p ρ η b c sqrtc : A) (x : Fin 4 → A) : V :=
  let C := normalizedPriceCoefficients (𝕂 := 𝕂) c sqrtc x
  D 0 (C.1 * p) + D 1 (ρ * η * C.2 * p) + D 2 (η^2 * p) - D 3 (b*p)

/-- Each normalized price coefficient delivers the four-factor norm
budget of Section 5 without an adjustment to the source norm. -/
theorem norm_normalizedPriceCoefficients_le (c sqrtc : A)
    (x : Fin 4 → A) (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let Q := ‖(1 : A)‖ + 2
    ‖(normalizedPriceCoefficients (𝕂 := 𝕂) c sqrtc x).1‖ ≤ ‖c‖ * Q^4 ∧
      ‖(normalizedPriceCoefficients (𝕂 := 𝕂) c sqrtc x).2‖ ≤ ‖sqrtc‖ * Q^4 := by
  intro Q
  have nQ : 0 ≤ Q := by positivity
  have a (i : Fin 4) : ‖1 + x i‖ ≤ Q := (norm_add_le _ _).trans (add_le_add le_rfl ((hx i).trans (by norm_num)))
  have inv : ‖(1 + x 3)⁻¹ʳ‖ ≤ Q :=
    (Analysis.isUnit_one_add_and_norm_inverse_le_of_half (x 3) (hx 3)).2
  have sr (i : Fin 4) : ‖sqrtOneAdd (𝕂 := 𝕂) (x i)‖ ≤ Q :=
    (fractionalPowers_norm_le (𝕂 := 𝕂) (x i) (hx i)).1
  have si : ‖invSqrtOneAdd (𝕂 := 𝕂) (x 3)‖ ≤ Q :=
    (fractionalPowers_norm_le (𝕂 := 𝕂) (x 3) (hx 3)).2
  have product (u v w z : A)
      (hu : ‖u‖ ≤ Q) (hv : ‖v‖ ≤ Q) (hw : ‖w‖ ≤ Q) (hz : ‖z‖ ≤ Q) :
      ‖u*v*w*z‖ ≤ Q^4 := by
    have grow (q r : A) (C : ℝ) (hq : ‖q‖ ≤ C) (hr : ‖r‖ ≤ Q) :
        ‖q*r‖ ≤ C*Q := (norm_mul_le _ _).trans (mul_le_mul hq hr (norm_nonneg _) ((norm_nonneg _).trans hq))
    calc
      _ ≤ Q*Q*Q*Q := grow _ _ _ (grow _ _ _ (grow _ _ _ hu hv) hw) hz
      _ = _ := by ring
  exact ⟨(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (product _ _ _ _ (a 0) (a 1) (a 2) inv) (norm_nonneg _)),
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (product _ _ _ _ (sr 0) (sr 1) (sr 2) si) (norm_nonneg _))⟩

/-- The normalized source has the coefficient bound of Section 5,
with the spatial operator factor equal to one for the present norms. -/
theorem norm_normalizedNonlinearSource_le (D : Fin 4 → A →L[𝕂] V)
    (hD : ∀ i, ‖D i‖ ≤ 1)
    (p ρ η b c sqrtc : A) (x : Fin 4 → A)
    (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let Q := ‖(1 : A)‖ + 2
    ‖normalizedNonlinearSource D p ρ η b c sqrtc x‖ ≤
      ‖p‖ * (Q^4 * (‖c‖ + ‖ρ‖ * ‖η‖ * ‖sqrtc‖) + ‖η‖^2 + ‖b‖) := by
  intro Q
  let C := normalizedPriceCoefficients (𝕂 := 𝕂) c sqrtc x
  have apply_bound (i : Fin 4) (q : A) : ‖D i q‖ ≤ ‖q‖ :=
    ((D i).le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg _) (hD i))
  have hc : ‖C.1‖ ≤ ‖c‖ * Q^4 := (norm_normalizedPriceCoefficients_le (𝕂 := 𝕂) c sqrtc x hx).1
  have hs : ‖C.2‖ ≤ ‖sqrtc‖ * Q^4 := (norm_normalizedPriceCoefficients_le (𝕂 := 𝕂) c sqrtc x hx).2
  have h₀ : ‖D 0 (C.1*p)‖ ≤ ‖c‖*Q^4*‖p‖ :=
    (apply_bound 0 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  have h₁ : ‖D 1 (ρ*η*C.2*p)‖ ≤ ‖ρ‖*‖η‖*(‖sqrtc‖*Q^4)*‖p‖ := by
    refine (apply_bound 1 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hs (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have h₂ : ‖D 2 (η^2*p)‖ ≤ ‖η‖^2*‖p‖ :=
    (apply_bound 2 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_pow_le' η (by norm_num)) (norm_nonneg _)))
  have h₃ : ‖D 3 (b*p)‖ ≤ ‖b‖*‖p‖ := (apply_bound 3 _).trans (norm_mul_le _ _)
  change ‖D 0 (C.1*p) + D 1 (ρ*η*C.2*p) + D 2 (η^2*p) - D 3 (b*p)‖ ≤ _
  calc
    _ ≤ (‖c‖*Q^4*‖p‖ + ‖ρ‖*‖η‖*(‖sqrtc‖*Q^4)*‖p‖) + ‖η‖^2*‖p‖ + ‖b‖*‖p‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) h₃)
    _ = _ := by ring

/-- The conservative reference-data expression for the nonlinear
source in Section 5, for contractive operators. -/
noncomputable def nonlinearSourceReferenceBound
    (p ρ η b c sqrtc : A) : ℝ :=
  let Q := ‖(1 : A)‖ + 2
  (‖p‖ + 1) * (Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + ‖b‖ + 1)

/-- The norm bound expressed using the unperturbed reference fields.
The relative price factors obey the half-ball conditions. -/
theorem norm_normalizedNonlinearSource_le_reference (D : Fin 4 → A →L[𝕂] V)
    (hD : ∀ i, ‖D i‖ ≤ 1)
    (p ρ η b c sqrtc p' ρ' η' b' : A)
    (x : Fin 4 → A)
    (hx : ∀ i, ‖x i‖ ≤ 1/2)
    (hp : ‖p' - p‖ ≤ 1) (hρ : ‖ρ' - ρ‖ ≤ 1) (hη : ‖η' - η‖ ≤ 1) (hb : ‖b' - b‖ ≤ 1) :
    ‖normalizedNonlinearSource D p' ρ' η' b' c sqrtc x‖ ≤
      nonlinearSourceReferenceBound p ρ η b c sqrtc := by
  let Q := ‖(1 : A)‖ + 2
  have nQ : 0 ≤ Q := by positivity
  have up (v w : A) (h : ‖v-w‖ ≤ 1) : ‖v‖ ≤ ‖w‖ + 1 := by
    calc
      ‖v‖ = ‖w + (v-w)‖ := congrArg (fun q : A => ‖q‖)
        ((add_comm _ _).trans (sub_add_cancel v w)).symm
      _ ≤ ‖w‖ + ‖v-w‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl h
  have np := up p' p hp
  have nr := up ρ' ρ hρ
  have ne := up η' η hη
  have nb := up b' b hb
  refine (norm_normalizedNonlinearSource_le D hD p' ρ' η' b' c sqrtc x hx).trans ?_
  change ‖p'‖ * (Q^4 * (‖c‖ + ‖ρ'‖ * ‖η'‖ * ‖sqrtc‖) + ‖η'‖^2 + ‖b'‖) ≤
    (‖p‖ + 1) * (Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + ‖b‖ + 1)
  have e : Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + ‖b‖ + 1 =
      Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + (‖b‖ + 1) := by ring
  rw [e]
  gcongr

/-- The four relative increments for the normalized price coefficients.
The inverse fields are from the unperturbed reference. -/
noncomputable def relativePriceIncrements (P : A →L[𝕂] A)
    (p v inva invv invq invA dp da dv : A) :
    Fin 4 → A :=
  ![da * inva, dv * invv, P dp * invq,
    (P ((v+dv)*(p+dp)) - P (v*p)) * invA]

omit [CompleteSpace A] in
/-- The finite-radius conditions of Section 5 put the four relative
price increments in the half ball of the Banach algebra. -/
theorem norm_relativePriceIncrements_le_half (P : A →L[𝕂] A) (hP : ‖P‖ ≤ 1)
    (p v inva invv invq invA dp da dv : A)
    {R : ℝ} (hR : R ≤ 1) (hp : ‖dp‖ ≤ R) (ha : ‖da‖ ≤ R) (hv : ‖dv‖ ≤ R)
    (hra : R * ‖inva‖ ≤ 1/2) (hrv : R * ‖invv‖ ≤ 1/2) (hrq : R * ‖invq‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖invA‖ ≤ 1/2)
    (i : Fin 4) :
    ‖relativePriceIncrements P p v inva invv invq invA dp da dv i‖ ≤ 1/2 := by
  have projection_bound (x : A) : ‖P x‖ ≤ ‖x‖ :=
    (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have mul_bound (u w : A) (hu : ‖u‖ ≤ R) (hw : R*‖w‖ ≤ 1/2) :
      ‖u*w‖ ≤ 1/2 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans hw)
  fin_cases i
  · exact mul_bound da inva ha hra
  · exact mul_bound dv invv hv hrv
  · exact mul_bound _ invq ((projection_bound dp).trans hp) hrq
  · change ‖(P ((v+dv)*(p+dp)) - P (v*p)) * invA‖ ≤ _
    rw [← map_sub]
    have hdecomp : (v+dv)*(p+dp) - v*p = v*dp + dv*p + dv*dp := by ring
    have H₁ : ‖v*dp‖ ≤ R * ‖v‖ := (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hp (norm_nonneg v)).trans_eq (mul_comm _ _))
    have H₂ : ‖dv*p‖ ≤ R * ‖p‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
    have H₃ : ‖dv*dp‖ ≤ R * 1 := (norm_mul_le _ _).trans
      (mul_le_mul hv (hp.trans hR) (norm_nonneg dp) ((norm_nonneg dv).trans hv))
    have hbound : ‖(v+dv)*(p+dp) - v*p‖ ≤ R*(‖v‖+‖p‖+1) := by
      rw [hdecomp]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H₁ H₂)) H₃)).trans_eq (by ring)
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
      ((projection_bound _).trans hbound) (norm_nonneg _)).trans hrA)

/-- The conservative source bound holds on the data radius when
using the four relative increments of the normalized coefficients. -/
theorem norm_normalizedNonlinearSource_le_data_radius (P : A →L[𝕂] A) (hP : ‖P‖ ≤ 1)
    (D : Fin 4 → A →L[𝕂] V) (hD : ∀ i, ‖D i‖ ≤ 1)
    (p v ρ η b c sqrtc inva invv invq invA dp da dv dρ dη db : A)
    {R : ℝ} (hR : R ≤ 1) (hp : ‖dp‖ ≤ R) (ha : ‖da‖ ≤ R) (hv : ‖dv‖ ≤ R)
    (hρ : ‖dρ‖ ≤ R) (hη : ‖dη‖ ≤ R) (hb : ‖db‖ ≤ R)
    (hra : R * ‖inva‖ ≤ 1/2) (hrv : R * ‖invv‖ ≤ 1/2) (hrq : R * ‖invq‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖invA‖ ≤ 1/2) :
    ‖normalizedNonlinearSource D (p+dp) (ρ+dρ) (η+dη) (b+db) c sqrtc
      (relativePriceIncrements P p v inva invv invq invA dp da dv)‖ ≤
      nonlinearSourceReferenceBound p ρ η b c sqrtc := by
  refine norm_normalizedNonlinearSource_le_reference D hD p ρ η b c sqrtc _ _ _ _ _
    (norm_relativePriceIncrements_le_half P hP p v inva invv invq invA dp da dv hR hp ha hv hra hrv hrq hrA)
    ?_ ?_ ?_ ?_
  · simpa only [add_sub_cancel_left] using hp.trans hR
  · simpa only [add_sub_cancel_left] using hρ.trans hR
  · simpa only [add_sub_cancel_left] using hη.trans hR
  · simpa only [add_sub_cancel_left] using hb.trans hR

variable [Nontrivial A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]

/-- The factorized source is analytic in any analytic family of
inputs whose four relative perturbations lie in the open unit ball. -/
theorem analyticAt_normalizedNonlinearSource {e : E}
    (D : Fin 4 → A →L[𝕂] V)
    (p ρ η b : E → A) (c sqrtc : A)
    (x : E → Fin 4 → A)
    (hp : AnalyticAt 𝕂 p e) (hρ : AnalyticAt 𝕂 ρ e) (hη : AnalyticAt 𝕂 η e) (hb : AnalyticAt 𝕂 b e)
    (hx : ∀ i, AnalyticAt 𝕂 (fun z => x z i) e)
    (hu : ∀ i, ‖x e i‖ < 1) :
    AnalyticAt 𝕂 (fun z => normalizedNonlinearSource D (p z) (ρ z) (η z) (b z) c sqrtc (x z)) e := by
  have he (i : Fin 4) : x e i ∈ Metric.eball (0 : A) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    exact mem_ball_zero_iff.mpr (hu i)
  have hInv : AnalyticAt 𝕂 (fun z => (1 + x z 3)⁻¹ʳ) e :=
    ((hasFPowerSeriesOnBall_inverse_one_add 𝕂 A).analyticAt_of_mem (he 3)).comp (f := fun z : E => x z 3) (hx 3)
  have hroot (i : Fin 4) :
      AnalyticAt 𝕂 (fun z => sqrtOneAdd (𝕂 := 𝕂) (x z i)) e :=
    ((Analysis.binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one 𝕂 A (1 / 2) (by norm_num)).analyticAt_of_mem (he i)).comp (f := fun z : E => x z i) (hx i)
  have hInvRoot : AnalyticAt 𝕂 (fun z => invSqrtOneAdd (𝕂 := 𝕂) (x z 3)) e :=
    ((Analysis.binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one 𝕂 A (-(1 : ℝ) / 2) (by norm_num)).analyticAt_of_mem (he 3)).comp (f := fun z : E => x z 3) (hx 3)
  have ha (i : Fin 4) : AnalyticAt 𝕂 (fun z => 1 + x z i) e := analyticAt_const.add (hx i)
  have hC : AnalyticAt 𝕂 (fun z => (normalizedPriceCoefficients (𝕂 := 𝕂) c sqrtc (x z)).1) e :=
    analyticAt_const.mul ((((ha 0).mul (ha 1)).mul (ha 2)).mul hInv)
  have hS : AnalyticAt 𝕂 (fun z => (normalizedPriceCoefficients (𝕂 := 𝕂) c sqrtc (x z)).2) e :=
    analyticAt_const.mul ((((hroot 0).mul (hroot 1)).mul (hroot 2)).mul hInvRoot)
  have act (i : Fin 4) (q : E → A) (hq : AnalyticAt 𝕂 q e) :
      AnalyticAt 𝕂 (fun z => D i (q z)) e :=
    ((D i).analyticAt (q e)).comp hq
  exact (((act 0 _ (hC.mul hp)).add (act 1 _ (((hρ.mul hη).mul hS).mul hp))).add
      (act 2 _ ((hη.pow 2).mul hp))).sub (act 3 _ (hb.mul hp))

/-- The coupled source on the increments of density, local variance, factor variance,
correlation, factor volatility and drift, in that order. -/
noncomputable def sourceOnIncrements (P : A →L[𝕂] A) (D : Fin 4 → A →L[𝕂] V)
    (p v ρ η b c sqrtc inva invv invq invA : A) (d : Fin 6 → A) : V :=
  normalizedNonlinearSource D (p + d 0) (ρ + d 3) (η + d 4) (b + d 5) c sqrtc
    (relativePriceIncrements P p v inva invv invq invA (d 0) (d 1) (d 2))

/-- The source is analytic on the increment ball and bounded by the reference-data
expression, for either scalar field and any contractive fibre and source operators. -/
theorem analyticOnNhd_and_norm_sourceOnIncrements (P : A →L[𝕂] A) (hP : ‖P‖ ≤ 1)
    (D : Fin 4 → A →L[𝕂] V) (hD : ∀ i, ‖D i‖ ≤ 1)
    (p v ρ η b c sqrtc inva invv invq invA : A) {R : ℝ} (hR : R ≤ 1)
    (hra : R * ‖inva‖ ≤ 1/2) (hrv : R * ‖invv‖ ≤ 1/2) (hrq : R * ‖invq‖ ≤ 1/2)
    (hrA : R * (‖v‖ + ‖p‖ + 1) * ‖invA‖ ≤ 1/2) :
    let N := sourceOnIncrements P D p v ρ η b c sqrtc inva invv invq invA
    AnalyticOnNhd 𝕂 N (ball 0 R) ∧
      ∀ d ∈ ball 0 R, ‖N d‖ ≤ nonlinearSourceReferenceBound p ρ η b c sqrtc := by
  intro N
  have bd {d : Fin 6 → A} (hd : d ∈ ball 0 R) (i : Fin 6) : ‖d i‖ ≤ R :=
    (norm_le_pi_norm d i).trans (mem_ball_zero_iff.mp hd).le
  refine ⟨?_, ?_⟩
  · intro d hd
    let x (e : Fin 6 → A) := relativePriceIncrements P p v inva invv invq invA (e 0) (e 1) (e 2)
    have hunit (i : Fin 4) : ‖x d i‖ < 1 :=
      (norm_relativePriceIncrements_le_half P hP p v inva invv invq invA (d 0) (d 1) (d 2)
        hR (bd hd 0) (bd hd 1) (bd hd 2) hra hrv hrq hrA i).trans_lt (by norm_num)
    have ha (i : Fin 6) : AnalyticAt 𝕂 (fun (e : Fin 6 → A) => e i) d :=
      (ContinuousLinearMap.proj (R := 𝕂) (φ := fun _ : Fin 6 => A) i).analyticAt d
    have hb (u : A) (i : Fin 6) : AnalyticAt 𝕂 (fun (e : Fin 6 → A) => u + e i) d :=
      analyticAt_const.add (ha i)
    have proj (f : (Fin 6 → A) → A) (hf : AnalyticAt 𝕂 f d) :
        AnalyticAt 𝕂 (fun e => P (f e)) d :=
      (P.analyticAt (f d)).comp hf
    have hx (i : Fin 4) : AnalyticAt 𝕂 (fun e => x e i) d := by
      fin_cases i
      · exact (ha 1).mul analyticAt_const
      · exact (ha 2).mul analyticAt_const
      · exact (proj _ (ha 0)).mul analyticAt_const
      · exact ((proj _ ((hb v 2).mul (hb p 0))).sub analyticAt_const).mul analyticAt_const
    exact analyticAt_normalizedNonlinearSource D _ _ _ _ c sqrtc x
      (hb p 0) (hb ρ 3) (hb η 4) (hb b 5) hx hunit
  · intro d hd
    exact norm_normalizedNonlinearSource_le_data_radius P hP D hD p v ρ η b c sqrtc inva invv invq invA
      (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) hR (bd hd 0) (bd hd 1) (bd hd 2)
      (bd hd 3) (bd hd 4) (bd hd 5) hra hrv hrq hrA

end DufetelleMath.MathematicalFinance.BanachLSV
