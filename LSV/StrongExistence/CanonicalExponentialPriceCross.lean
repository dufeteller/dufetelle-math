/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalExponentialPriceBracket
import LSV.PlanarStoppedDriftProductIdentity

/-! Mixed compensator of the centered price and compensated log-price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
/-- Generator of the product of the price and the log-price. -/
theorem generator_exponential_price_mul_log (c : PlanarCoefficientField)
    (hDC : ∀ w, c.drift 0 w = -c.covariance 0 w / 2)
    (w : ℝ × (ℝ × ℝ)) :
    c.generator (fun z => Real.exp z.1 * z.1) w =
      Real.exp w.2.1 * c.drift 0 w +
        Real.exp w.2.1 * c.covariance 0 w := by
  let f : ℝ × ℝ → ℝ := fun z => Real.exp z.1
  have hf : ContDiff ℝ ∞ f := by fun_prop
  change c.generator (fun z => f z * planarPathCoordinate 0 z) w = _
  rw [c.generator_smooth_product f (planarPathCoordinate 0)
    hf (planarPathCoordinate_smooth 0)]
  simp only [f, generator_exponential_price c hDC, exponential_price_partialX,
    exponential_price_partialY, PlanarCoefficientField.generator_coordinate,
    planarPathCoordinate_partialX, planarPathCoordinate_partialY, ite_true, mul_zero, zero_mul,
    mul_one, add_zero, zero_add]
  change _ + c.covariance 0 w * Real.exp w.2.1 = _
  ring

private theorem stopped_initial_multiplier_martingale (P : ProbabilityMeasure (VectorPath d.T))
    (n : ℕ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) (b : ℝ) (hb : 0 ≤ b)
    (hfbound : ∀ z, ‖z‖ ≤ (n : ℝ) → ‖f z‖ ≤ b)
    (M : Icc (0 : ℝ) d.T → VectorPath d.T → ℝ)
    (hM : Martingale M (relativeCompletedFiltration (P : Measure _) (planarNaturalPathFiltration d.T))
      (P : Measure _))
    (h0 : ∀ t u, min t (planarPathExit d.T hT.le (n : ℝ) u) = ⟨0, le_rfl, hT.le⟩ → M t u = 0) :
    Martingale (fun t u => f (u ⟨0, le_rfl, hT.le⟩) * M t u)
      (relativeCompletedFiltration (P : Measure _) (planarNaturalPathFiltration d.T)) (P : Measure _) := by
  let μ : Measure (VectorPath d.T) := P
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  let t₀ : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  let A := fun u : VectorPath d.T => if ‖u t₀‖ < (n : ℝ) then f (u t₀) else 0
  have hA : StronglyMeasurable[ℱ t₀] A := by
    apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t₀)
    apply planarPathPast_stronglyMeasurable_of_measurable t₀
    · exact (hf.comp (ContinuousMap.measurable_eval t₀)).ite
        (measurableSet_lt (ContinuousMap.measurable_eval t₀).norm measurable_const) measurable_const
    · intro u v huv
      exact congrArg (fun z : ℝ × ℝ => if ‖z‖ < (n : ℝ) then f z else 0) (huv t₀ le_rfl)
  have hAb (u : VectorPath d.T) : ‖A u‖ ≤ b := by
    by_cases h : ‖u t₀‖ < (n : ℝ)
    · simpa only [A, ite_eq_left h] using hfbound _ h.le
    · simpa only [A, ite_eq_right h, norm_zero] using hb
  have hz : ∀ t ≤ t₀, ∀ u, M t u = 0 := by
    intro t ht u
    exact h0 t u (by
      rw [le_antisymm ht t.property.1, min_eq_left (show t₀ ≤ planarPathExit d.T hT.le (n : ℝ) u
        from (planarPathExit d.T hT.le (n : ℝ) u).property.1)])
  have hAM := martingale_mul_after_zero μ ℱ M hM t₀ hz A hA
    (fun t => (hM.integrable t).bdd_mul ((hA.mono (ℱ.le t₀)).aestronglyMeasurable)
      (ae_of_all _ hAb))
  convert hAM using 1
  funext t u
  by_cases h : ‖u t₀‖ < (n : ℝ)
  · simp only [A, ite_eq_left h, t₀]
  · have he := planarPathExit_zero_of_initial_ge d.T hT.le (n : ℝ) u (le_of_not_gt h)
    have hm := h0 t u (by rw [he, min_eq_right (show t₀ ≤ t from t.property.1)])
    simp only [hm, mul_zero]

/-- At each spatial exit, the mixed compensator is the integral of the
original local variance times the price. The log-price drift is removed by
the existing martingale-primitive integration by parts. -/
theorem stopped_exponential_price_cross
    (d : OriginalLSVCoefficientValues) {hT : 0 < d.T}
    (c : PlanarCoefficientField) (P : ProbabilityMeasure (VectorPath d.T))
    (hDC : ∀ w, c.drift 0 w = -c.covariance 0 w / 2)
    (hi : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (c.generator φ)
        ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
          (planarPathMarginal_continuous d.T hT.le P)))
    (hG : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Martingale (c.pathGeneratorCompensated φ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P : Measure (VectorPath d.T)))
    (hBi : Integrable (fun w : ℝ × VectorPath d.T =>
      c.drift 0 (w.1, w.2 (scalarTimeClamp d.T hT.le w.1)))
      ((volume.restrict (Ioc 0 d.T)).prod (P : Measure (VectorPath d.T))))
    (V : Icc (0 : ℝ) d.T → VectorPath d.T → ℝ)
    (hVa : StronglyAdapted (relativeCompletedFiltration (P : Measure _) (planarNaturalPathFiltration d.T)) V)
    (hVc : ∀ u, Continuous (V · u))
    (hVe : ∀ᵐ u ∂(P : Measure (VectorPath d.T)), ∀ t, V t u = c.pathCompensated d.T hT.le 0 t u)
    (n : ℕ) :
    let μ : Measure (VectorPath d.T) := P
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    let τ := planarPathExit d.T hT.le (n : ℝ)
    let S := fun t (u : VectorPath d.T) =>
      Real.exp (u (min t (τ u))).1 - Real.exp (u ⟨0, le_rfl, hT.le⟩).1
    let Q := fun w : ℝ × (ℝ × ℝ) =>
      Real.exp w.2.1 * c.covariance 0 w
    Martingale (fun t u => S t u * V (min t (τ u)) u -
      planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u) ℱ μ := by
  intro μ ℱ τ S Q
  let : Nonempty (Icc (0 : ℝ) d.T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  let f : ℝ × ℝ → ℝ := fun z => Real.exp z.1
  let g := planarPathCoordinate 0
  let B := c.drift 0
  let L := fun t u => c.pathCompensated d.T hT.le 0 (min t (τ u)) u
  let D := stoppedIntegrand (fun t (u : VectorPath d.T) => B (t.val, u t)) τ
  let A := d.progressivePrimitive hT.le D
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hg : ContDiff ℝ ∞ g := planarPathCoordinate_smooth _
  have hs : Martingale S ℱ μ := (d.stopped_exponential_price_bracket (hT := hT) c P hDC hi hG n).1
  have hsC (u : VectorPath d.T) : Continuous (S · u) :=
    (Real.continuous_exp.comp (continuous_fst.comp
      (u.continuous.comp (continuous_id.min continuous_const)))).sub continuous_const
  have hsB (u : VectorPath d.T) (t : Icc (0 : ℝ) d.T) : ‖S t u‖ ≤ 2 * Real.exp (n : ℝ) := by
    by_cases h : ‖u t₀‖ < (n : ℝ)
    · have h₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans ((norm_fst_le
          (u (min t (τ u)))).trans (planarPathExit_stopped_norm_le d.T hT.le (n : ℝ) u h t)))
      have h₂ := Real.exp_le_exp.mpr ((le_abs_self _).trans ((norm_fst_le (u t₀)).trans h.le))
      change ‖Real.exp (u (min t (τ u))).1 - Real.exp (u t₀).1‖ ≤ _
      apply (norm_sub_le _ _).trans
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
      linarith
    · have he : τ u = t₀ := planarPathExit_zero_of_initial_ge d.T hT.le (n : ℝ) u (le_of_not_gt h)
      change ‖Real.exp (u (min t (τ u))).1 - Real.exp (u t₀).1‖ ≤ _
      rw [he, min_eq_right (show t₀ ≤ t from t.property.1), sub_self, norm_zero]
      positivity
  have hL : Martingale L ℱ μ := by
    have hh := d.planar_smooth_generator_stopped_martingale_of_compact_tests hT c P
      hi hG g hg n
    rwa [c.pathGeneratorCompensated_coordinate] at hh
  have hL0 (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) (he : min t (τ u) = t₀) : L t u = 0 := by
    dsimp only [L]
    rw [he, c.pathCompensated_zero]
  have hs0 (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) (he : min t (τ u) = t₀) : S t u = 0 := by
    change Real.exp (u (min t (τ u))).1 - Real.exp (u t₀).1 = 0
    rw [he, sub_self]
  have hfL := stopped_initial_multiplier_martingale (d := d) (hT := hT) P n f hf.continuous.measurable
    (Real.exp (n : ℝ)) (Real.exp_nonneg _) (fun z hz => by
      change ‖Real.exp z.1‖ ≤ _
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((norm_fst_le z).trans hz))) L hL hL0
  have hgS := stopped_initial_multiplier_martingale (d := d) (hT := hT) P n g hg.continuous.measurable
    (n : ℝ) (Nat.cast_nonneg _) (fun z hz => (planarPathCoordinate_abs_le_norm 0 z).trans hz) S hs hs0
  have hR := d.planar_smooth_generator_stopped_martingale_of_compact_tests hT c P
    hi hG (fun z => f z * g z) (hf.mul hg) n
  have hτ : IsStoppingTime ℱ (fun u => (τ u : WithTop (Icc (0 : ℝ) d.T))) :=
    fun t => le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le (n : ℝ) t)
  have hBp : IsStronglyProgressive ℱ (fun t (u : VectorPath d.T) => B (t.val, u t)) := by
    intro t
    exact (planarPathCoefficient_progressive d.T B (c.drift_measurable 0) t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hDP : IsStronglyProgressive ℱ D := stoppedIntegrand_progressive ℱ _ hBp τ hτ
  have hBF : Integrable (fun w : ℝ × VectorPath d.T =>
      d.progressiveRealExtension hT.le (fun t u => B (t.val, u t)) w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ) := by
    apply hBi.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    dsimp only [progressiveRealExtension]
    rw [scalarTimeClamp_value d.T hT.le w.1 ⟨hw.1.le, hw.2⟩]
  have hDi := d.stoppedIntegrand_integrable_timeLaw hT.le μ ℱ _ hBp hBF τ hτ
  have hAS := d.martingalePrimitiveProduct_martingale hT.le μ ℱ S hs hsC
    (2 * Real.exp (n : ℝ)) (ae_of_all _ hsB) D hDP hDi
  have hAlg (t : Icc (0 : ℝ) d.T) :
      (fun u => c.pathGeneratorCompensated (fun z => f z * g z) d.T hT.le (min t (τ u)) u -
        f (u t₀) * L t u - g (u t₀) * S t u - d.martingalePrimitiveProduct hT.le S D t u)
      =ᵐ[μ] (fun u => S t u * V (min t (τ u)) u -
        planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u) := by
    filter_upwards [hVe, hBi.prod_left_ae, hDi.prod_left_ae] with u hu hb hd
    let v := min t (τ u)
    let z := fun r => u (scalarTimeClamp d.T hT.le r)
    let bs := fun r => B (r, z r)
    let qs := fun r => Q (r, z r)
    have hp : A t u = ∫ r in Ioc 0 v.val, bs r :=
      d.planar_stopped_coefficient_primitive_eq hT.le B τ t u
    have hc : Continuous (fun r => f (z r)) :=
      hf.continuous.comp (u.continuous.comp (scalarTimeClamp d.T hT.le).continuous)
    have hbi : IntegrableOn bs (Ioc 0 d.T) := hb
    have hbt := hbi.mono_set (Ioc_subset_Ioc le_rfl v.property.2)
    have hft := hbt.continuousOn_mul_of_subset hc.continuousOn
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    have hqt : IntegrableOn qs (Ioc 0 v.val) := by
      have heq : qs = fun r => -2 * (f (z r) * bs r) := by
        funext r
        change f (z r) * c.covariance 0 (r, z r) =
          -2 * (f (z r) * c.drift 0 (r, z r))
        rw [hDC]
        ring
      rw [heq]
      exact hft.const_mul (-2 : ℝ)
    have hgen : planarPathCoefficientIntegral (c.generator (fun z => f z * g z))
        d.T hT.le v.val u = (∫ r in Ioc 0 v.val, f (z r) * bs r) + ∫ r in Ioc 0 v.val, qs r := by
      rw [← integral_add hft hqt]
      apply integral_congr_ae
      exact ae_of_all _ (fun r => generator_exponential_price_mul_log c hDC (r, z r))
    have hSL : (∫ r in Ioc 0 t.val,
        d.progressiveRealExtension hT.le D r u * d.progressiveRealExtension hT.le S r u) =
        (∫ r in Ioc 0 v.val, f (z r) * bs r) - f (u t₀) * A t u := by
      let F := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) =>
        (f (u t) - f (u t₀)) * B (t.val, u t)
      calc
        _ = d.progressivePrimitive hT.le (stoppedIntegrand F τ) t u := by
          apply integral_congr_ae
          apply ae_of_all
          intro r
          let a := scalarTimeClamp d.T hT.le r
          change D a u * S a u = stoppedIntegrand F τ a u
          by_cases h : a ≤ τ u
          · simp only [D, stoppedIntegrand, h, ite_true, F]
            change B (a.val, u a) * (f (u (min a (τ u))) - f (u t₀)) = _
            rw [min_eq_left h, mul_comm]
          · simp only [D, stoppedIntegrand, h, ite_false, zero_mul]
        _ = ∫ r in Ioc 0 v.val, (f (z r) - f (u t₀)) * bs r := by
          rw [progressivePrimitive, d.stoppedIntegrand_primitive_prefix]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          dsimp only [progressiveRealExtension, F, z, bs]
          rw [scalarTimeClamp_value d.T hT.le r ⟨hr.1.le, hr.2.trans v.property.2⟩]
        _ = _ := by
          rw [hp, ← integral_const_mul, ← integral_sub hft (hbt.const_mul (f (u t₀)))]
          apply integral_congr_ae
          exact ae_of_all _ (fun _ => sub_mul _ _ _)
    rw [hu]
    change f (u v) * g (u v) - f (u t₀) * g (u t₀) -
      planarPathCoefficientIntegral (c.generator (fun z => f z * g z)) d.T hT.le v.val u -
      f (u t₀) * L t u - g (u t₀) * S t u -
        (A t u * S t u - (∫ r in Ioc 0 t.val,
          d.progressiveRealExtension hT.le D r u * d.progressiveRealExtension hT.le S r u)) =
      S t u * L t u - (∫ r in Ioc 0 v.val, qs r)
    rw [hgen, hSL]
    have hAL : L t u = g (u v) - g (u t₀) - A t u := by
      rw [hp]
      rfl
    rw [hAL]
    change _ = _
    dsimp only [S, f, v]
    ring
  let Y := fun t u => S t u * V (min t (τ u)) u -
    planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u
  have hYm (t : Icc (0 : ℝ) d.T) : Measurable (Y t) := by
    have hcoord : StronglyAdapted ℱ (fun t u => V (min t (τ u)) u) := by
      convert hVa.stoppedProcess hVc hτ using 1
      funext t u
      unfold stoppedProcess
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hQm : Measurable Q := measurable_snd.fst.exp.mul (c.covariance_measurable 0)
    have hQp : IsStronglyProgressive ℱ (fun t (u : VectorPath d.T) => Q (t.val, u t)) := by
      intro t
      exact (planarPathCoefficient_progressive d.T Q hQm t).mono
        (sup_le_sup le_rfl (MeasurableSpace.comap_mono
          (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
    have hm := d.progressiveRealExtension_measurable hT.le ℱ _
      (stoppedIntegrand_progressive ℱ _ hQp τ hτ)
    have hprim : Measurable (fun u =>
        planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u) := by
      simp_rw [← d.planar_stopped_coefficient_primitive_eq hT.le Q τ t]
      exact (hm.stronglyMeasurable.integral_prod_left').measurable
    exact ((((hs.stronglyAdapted t).mono (ℱ.le t)).measurable).mul
      ((hcoord t).mono (ℱ.le t)).measurable).sub hprim
  have hY := ((hR.sub hfL).sub hgS).sub hAS
  have hYa : StronglyAdapted ℱ Y := by
    have hh := stronglyAdapted_relativeCompleted_of_ae μ ℱ Y hYm
      (fun t => (hY.stronglyAdapted t).aestronglyMeasurable.congr (hAlg t))
    simpa only [relativeCompletedFiltration_idempotent, ℱ] using hh
  exact hY.congr hYa hAlg

end LSV.OriginalLSVCoefficientValues

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- Generator of the product of the price and the log-price. -/
theorem original_generator_exponential_price_mul_log (H : WholeSpaceGeneratorFluxes C)
    (w : ℝ × (ℝ × ℝ)) :
    (C.originalPathField H).generator (fun z => Real.exp z.1 * z.1) w =
      Real.exp w.2.1 * (C.originalPathField H).drift 0 w +
        Real.exp w.2.1 * d.wholeSpaceEffectiveVariance C.density w :=
  generator_exponential_price_mul_log (C.originalPathField H) (fun _ => rfl) w

/-- At each spatial exit, the mixed compensator is the integral of the
original local variance times the price. The log-price drift is removed by
the existing martingale-primitive integration by parts. -/
theorem OriginalCovariancePathLaw.stopped_exponential_price_cross
    {H : WholeSpaceGeneratorFluxes C} (P : C.OriginalCovariancePathLaw H) (n : ℕ) :
    let μ : Measure (VectorPath d.T) := P.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    let τ := planarPathExit d.T hT.le (n : ℝ)
    let S := fun t (u : VectorPath d.T) =>
      Real.exp (u (min t (τ u))).1 - Real.exp (u ⟨0, le_rfl, hT.le⟩).1
    let Q := fun w : ℝ × (ℝ × ℝ) =>
      Real.exp w.2.1 * d.wholeSpaceEffectiveVariance C.density w
    Martingale (fun t u => S t u * P.coordinate 0 (min t (τ u)) u -
      planarPathCoefficientIntegral Q d.T hT.le (min t (τ u)).val u) ℱ μ :=
  d.stopped_exponential_price_cross (hT := hT) (C.originalPathField H) P.pathLaw (fun _ => rfl)
    (fun φ hφ hc => by
      rw [P.occupation.trans C.occupation.symm]
      exact C.originalPathField_generator_integrable H φ hφ hc)
    P.generator_martingales
    ((C.original_path_field_coefficients_integrable_timeLaw H P.pathLaw P.marginals).1 0)
    (P.coordinate 0) (P.coordinate_adapted 0) (P.coordinate_continuous 0)
    (P.coordinate_original.mono (fun _ hu => hu 0)) n

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
