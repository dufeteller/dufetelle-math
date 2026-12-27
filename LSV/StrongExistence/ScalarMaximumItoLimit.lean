/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumExpectedIto
import LSV.StrongExistence.ScalarMaximumGeneratorLimit

/-! The maximum satisfies the expected Itô identity after removing the
smoothing. The hypotheses allow both coordinates to be stopped by the
same stopping time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false

namespace LSV

/-- On the localized pair, the equal-coordinate parts have equal drift
and diffusion. The maximum uses the corresponding selection of the
drift and diffusion, with no remaining curvature term. -/
theorem scalarMaximum_expected_ito_bounded_pair
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (X Y : BoundedScalarItoData μ ℱ R L)
    (cross : Martingale (fun t ξ => X.mart t ξ*Y.mart t ξ -
      ∫ r in Ioc 0 t.val, X.diff r ξ*Y.diff r ξ) ℱ μ)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (A B K : ℝ) :
    let ν := μ.prod (volume.restrict (Ioc s.val t.val))
    let x := fun z : Ω × ℝ => X.state (scalarTimeClamp T hT z.2) z.1
    let y := fun z : Ω × ℝ => Y.state (scalarTimeClamp T hT z.2) z.1
    let σ := fun z : Ω × ℝ => X.diff z.2 z.1
    let τ := fun z : Ω × ℝ => Y.diff z.2 z.1
    let b := fun z : Ω × ℝ => X.drift z.2 z.1
    let c := fun z : Ω × ℝ => Y.drift z.2 z.1
    (∀ᵐ z ∂ν, |σ z| ≤ A ∧ |τ z| ≤ A ∧ |b z| ≤ B ∧ |c z| ≤ B ∧
      |σ z-τ z| ≤ K*|x z-y z| ∧ (x z=y z → b z=c z) ∧ (x z=y z → σ z=τ z)) →
    (∫ ξ, φ (max (X.state t ξ) (Y.state t ξ)) ∂μ) -
      (∫ ξ, φ (max (X.state s ξ) (Y.state s ξ)) ∂μ) =
      ∫ z, deriv φ (max (x z) (y z))*(if y z ≤ x z then b z else c z) +
        deriv (deriv φ) (max (x z) (y z))*(if y z ≤ x z then σ z else τ z)^2/2 ∂ν := by
  intro ν x y σ τ b c hb
  let ε := fun n : ℕ => 1/((n : ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have he₁ (n : ℕ) : ε n ≤ 1 := by dsimp [ε]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let m := fun n (u : Icc (0 : ℝ) T) ξ => smoothScalarMaximum (ε n) (X.state u ξ) (Y.state u ξ)
  have hEnd (u : Icc (0 : ℝ) T) : Tendsto (fun n => ∫ ξ, φ (m n u ξ) ∂μ) atTop
      (𝓝 (∫ ξ, φ (max (X.state u ξ) (Y.state u ξ)) ∂μ)) := by
    obtain ⟨C,hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro n
      have hm₀ : Measurable (fun ξ : Ω => (u,ξ)) := measurable_const.prodMk measurable_id
      have hx := X.measurable_state.comp hm₀
      have hy := Y.measurable_state.comp hm₀
      have hm : Measurable (m n u) :=
        ((hx.add hy).add ((smoothAbsolute_contDiff _ (he n)).continuous.measurable.comp
          (hx.sub hy))).div_const 2
      exact (hφ.continuous.measurable.comp hm).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ (fun ξ => hC _)
    · exact ae_of_all _ (fun ξ => hφ.continuous.continuousAt.tendsto.comp
        (smoothScalarMaximum_tendsto (X.state u ξ) (Y.state u ξ) ε he₀))
  have hs : Measurable (fun z : Ω × ℝ => (scalarTimeClamp T hT z.2,z.1)) :=
    (((scalarTimeClamp T hT).continuous.measurable.comp measurable_snd).prodMk measurable_fst)
  have hg := scalar_maximum_generator_integral_tendsto ν x y σ τ b c
    (X.measurable_state.comp hs) (Y.measurable_state.comp hs) X.measurable_diff Y.measurable_diff
    X.measurable_drift Y.measurable_drift hb φ hφ hφc ε he he₁ he₀
  dsimp only at hg
  exact tendsto_nhds_unique ((hEnd t).sub (hEnd s)) (hg.congr' (Eventually.of_forall (fun n =>
    (smoothScalarMaximum_expected_ito_bounded_pair hT μ ℱ R L hR hL X Y cross s t hst (ε n) (he n) φ hφ).symm)))

end LSV
