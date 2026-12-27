/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PlanarOneSidedUniqueness

/-!
# Comparison for a dissipative drift and a half-Hölder diffusion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open ProbabilityTheory
open scoped ContDiff
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {R L : ℝ}


theorem curvature_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ deriv (deriv (smoothAbsolute ε)) x ∧
    deriv (deriv (smoothAbsolute ε)) x ≤ ε⁻¹ := by
  rw [smoothAbsolute_curvature _ _ hε]
  have h : ε ≤ √(x^2 + ε^2) := (Real.le_sqrt hε.le (by positivity)).2
    (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨by positivity, (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hε.le h 3)).trans_eq (by field_simp)⟩

theorem scalar_absolute (hT : 0 ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (X : BoundedScalarItoData μ ℱ R L)
    (s t : Icc (0:ℝ) T) (hst : s ≤ t) (ε : ℝ) (hε : 0 < ε) :
    (∫ ξ, smoothAbsolute ε (X.state t ξ) ∂μ) - (∫ ξ, smoothAbsolute ε (X.state s ξ) ∂μ) =
      ∫ z : Ω × ℝ, deriv (smoothAbsolute ε) (X.state (scalarTimeClamp T hT z.2) z.1) *
        X.drift z.2 z.1 + deriv (deriv (smoothAbsolute ε))
        (X.state (scalarTimeClamp T hT z.2) z.1) * (X.diff z.2 z.1)^2/2
          ∂μ.prod (volume.restrict (Ioc s.val t.val)) := by
  have hc : Martingale (fun u ξ => X.mart u ξ * X.mart u ξ -
      ∫ r in Ioc 0 u.val, X.diff r ξ * X.diff r ξ) ℱ μ := by
    simpa only [pow_two] using X.compensator
  have h := smoothScalarMaximum_expected_ito_bounded_pair hT μ ℱ R L hR hL X X hc
    s t hst 1 zero_lt_one (smoothAbsolute ε) (smoothAbsolute_contDiff_order ε hε ∞)
  dsimp only at h
  have hmax (x : ℝ) : smoothScalarMaximum 1 x x = x := by
    simp [smoothScalarMaximum,smoothAbsolute]
  simp only [hmax] at h
  rw [h]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  ring

theorem scalar_zero (hT : 0 ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (X : BoundedScalarItoData μ ℱ R L) (σ : ℝ)
    (h₀ : ∀ᵐ ξ ∂μ, X.state ⟨0, le_rfl, hT⟩ ξ = 0)
    (hgen : ∀ᵐ z ∂μ.prod (volume.restrict (Ioc 0 T)),
      X.state (scalarTimeClamp T hT z.2) z.1 * X.drift z.2 z.1 ≤ 0 ∧
      (X.diff z.2 z.1)^2 ≤ |X.state (scalarTimeClamp T hT z.2) z.1| * σ^2) :
    ∀ᵐ ξ ∂μ, ∀ t, X.state t ξ = 0 := by
  let s : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  let D := fun z : Ω × ℝ => X.state (scalarTimeClamp T hT z.2) z.1
  let Q := fun z : Ω × ℝ => (X.diff z.2 z.1)^2
  have hm : Measurable D := X.measurable_state.comp
    (((scalarTimeClamp T hT).continuous.measurable.comp measurable_snd).prodMk measurable_fst)
  have hq : Measurable Q := X.measurable_diff.pow_const _
  have hi (t : Icc (0:ℝ) T) : Integrable (X.state t) μ :=
    (integrable_const R).mono' ((X.adapted t).mono (ℱ.le t)).aestronglyMeasurable
      (X.bound.mono fun _ h => (h t).1)
  have hpoint (t : Icc (0:ℝ) T) : ∀ᵐ ξ ∂μ, X.state t ξ = 0 := by
    let ν := μ.prod (volume.restrict (Ioc s.val t.val))
    have hν : ν ≤ μ.prod (volume.restrict (Ioc 0 T)) :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right t.2.2) le_rfl)
    have hg := ae_mono hν hgen
    have hc : (∫ ξ, |X.state t ξ| ∂μ) ≤ ∫ ξ, |X.state s ξ| ∂μ := by
      apply integral_abs_le_of_smoothAbsolute_comparison μ ν _ _ (hi t) (hi s) D Q
        (fun _ => σ^2) hm hq (integrable_const _)
        (Eventually.mono hg fun z hz => ⟨sq_nonneg _,hz.2,sq_nonneg _⟩)
        (fun n => 1/((n:ℝ)+1)) (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
      intro n
      let ε : ℝ := 1/((n:ℝ)+1)
      have hε : 0 < ε := by unfold ε; positivity
      have hk : Integrable (fun z => deriv (deriv (smoothAbsolute ε)) (D z)*Q z) ν := by
        refine ((X.square_diff.integrable_sq.mono_measure hν).const_mul ε⁻¹).mono' ?_ ?_
        · simp_rw [smoothAbsolute_curvature _ _ hε]
          exact (by fun_prop : Measurable (fun z => ε^2 / (√(D z^2 + ε^2))^3 * Q z)).aestronglyMeasurable
        exact ae_of_all _ fun z => by
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (curvature_le hε _).1 (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (curvature_le hε _).2 (sq_nonneg _)
      rw [← sub_le_iff_le_add',scalar_absolute hT hR hL X s t t.2.1 ε hε,← integral_div]
      have hd : Integrable (fun z => deriv (smoothAbsolute ε) (D z)*X.drift z.2 z.1) ν := by
        refine (X.integrable_drift.abs.mono_measure hν).mono' ?_ (ae_of_all _ fun z => ?_)
        · exact (((smoothAbsolute_contDiff _ hε).continuous_deriv (by decide)).measurable.comp hm
            |>.mul X.measurable_drift).aestronglyMeasurable
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (smoothAbsolute_abs_deriv_le_one _ _ hε)
      apply integral_mono_ae (hd.add (hk.div_const 2)) (hk.div_const 2)
      filter_upwards [hg] with z hz
      apply add_le_of_nonpos_left
      dsimp only
      rw [(smoothAbsolute_hasDerivAt _ _ hε).deriv,div_mul_eq_mul_div]
      exact div_nonpos_of_nonpos_of_nonneg hz.1 (sqrt_nonneg _)
    have he : (∫ ξ, |X.state s ξ| ∂μ) = 0 := by
      simpa using integral_congr_ae (μ := μ) (f := fun ξ => |X.state s ξ|)
        (g := fun _ => (0:ℝ)) (h₀.mono fun _ h => by dsimp only; rw [show X.state s _ = 0 from h,abs_zero])
    rw [he] at hc
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun _ => abs_nonneg _) (hi t).abs
      |>.mp (le_antisymm hc (integral_nonneg fun _ => abs_nonneg _))).mono fun _ h => abs_eq_zero.mp h
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) T)
  let : Countable S := hSc.to_subtype
  have hS : ∀ᵐ ξ ∂μ, ∀ t : S, X.state t.val ξ = 0 := ae_all_iff.2 (fun t => hpoint t.val)
  filter_upwards [hS,X.continuous_state] with ξ hξ hx t
  exact (show EqOn (X.state · ξ) 0 S from fun u hu => hξ ⟨u,hu⟩).closure
    hx continuous_const (hSd t)

end
end LSV.Calibration.CIR
