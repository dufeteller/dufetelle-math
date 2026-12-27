/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedIntegralUnitField

/-! Identification of a martingale as the sum of two martingales by their
actual diagonal and mixed compensators. -/

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- If the bracket density of the difference of three continuous martingales
vanishes, the first is indistinguishable from the sum of the other two. -/
theorem eq_sum_of_bracket_densities
    (d : OriginalLSVCoefficientValues) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (I J K : Icc (0 : ℝ) d.T → Ω → ℝ)
    (a b c ab ac bc : ℝ → Ω → ℝ)
    (hI : Martingale I ℱ μ) (hJ : Martingale J ℱ μ) (hK : Martingale K ℱ μ)
    (hIc : ∀ ω, Continuous (I · ω)) (hJc : ∀ ω, Continuous (J · ω))
    (hKc : ∀ ω, Continuous (K · ω))
    (hI0 : I ⊥ =ᵐ[μ] 0) (hJ0 : J ⊥ =ᵐ[μ] 0) (hK0 : K ⊥ =ᵐ[μ] 0)
    (hQII : Martingale (fun t ω => (I t ω)^2 - d.bracketDensityPrimitive a t ω) ℱ μ)
    (hQJJ : Martingale (fun t ω => (J t ω)^2 - d.bracketDensityPrimitive b t ω) ℱ μ)
    (hQKK : Martingale (fun t ω => (K t ω)^2 - d.bracketDensityPrimitive c t ω) ℱ μ)
    (hQIJ : Martingale (fun t ω => I t ω * J t ω - d.bracketDensityPrimitive ab t ω) ℱ μ)
    (hQIK : Martingale (fun t ω => I t ω * K t ω - d.bracketDensityPrimitive ac t ω) ℱ μ)
    (hQJK : Martingale (fun t ω => J t ω * K t ω - d.bracketDensityPrimitive bc t ω) ℱ μ)
    (hbudget : ∀ᵐ ω ∂μ, ∀ θ ∈ ({a,b,c,ab,ac,bc} : Set (ℝ → Ω → ℝ)),
      IntegrableOn (θ · ω) (Ioc 0 d.T))
    (hzero : ∀ᵐ ω ∂μ, ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      a s ω + b s ω + c s ω - 2 * ab s ω - 2 * ac s ω + 2 * bc s ω = 0) :
    ∀ᵐ ω ∂μ, ∀ t, I t ω = J t ω + K t ω := by
  let D := fun t ω => I t ω - J t ω - K t ω
  have hD : Martingale D ℱ μ := (hI.sub hJ).sub hK
  have hDc (ω : Ω) : Continuous (D · ω) := ((hIc ω).sub (hJc ω)).sub (hKc ω)
  have hD0 : D ⊥ =ᵐ[μ] 0 := by
    filter_upwards [hI0, hJ0, hK0] with ω hi hj hk
    simp [D, show I ⊥ ω = 0 from hi, show J ⊥ ω = 0 from hj, show K ⊥ ω = 0 from hk]
  have hprimitive (t : Icc (0 : ℝ) d.T) : ∀ᵐ ω ∂μ,
      d.bracketDensityPrimitive a t ω + d.bracketDensityPrimitive b t ω +
        d.bracketDensityPrimitive c t ω - 2 * d.bracketDensityPrimitive ab t ω -
        2 * d.bracketDensityPrimitive ac t ω + 2 * d.bracketDensityPrimitive bc t ω = 0 := by
    filter_upwards [hbudget, hzero] with ω hi hz
    have hes θ (hθ : θ ∈ ({a,b,c,ab,ac,bc} : Set (ℝ → Ω → ℝ))) :
        IntegrableOn (θ · ω) (Ioc 0 t.val) :=
      (hi θ hθ).mono_set (Ioc_subset_Ioc le_rfl t.property.2)
    have ha := hes a (by simp)
    have hb := hes b (by simp)
    have hc := hes c (by simp)
    have hab := (hes ab (by simp)).const_mul 2
    have hac := (hes ac (by simp)).const_mul 2
    have hbc := (hes bc (by simp)).const_mul 2
    have hab₁ : IntegrableOn (fun s => a s ω + b s ω) (Ioc 0 t.val) := ha.add hb
    have hab₂ : IntegrableOn (fun s => a s ω + b s ω + c s ω) (Ioc 0 t.val) := hab₁.add hc
    have hab₃ : IntegrableOn (fun s => a s ω + b s ω + c s ω - 2 * ab s ω)
        (Ioc 0 t.val) := hab₂.sub hab
    have hab₄ : IntegrableOn (fun s => a s ω + b s ω + c s ω - 2 * ab s ω - 2 * ac s ω)
        (Ioc 0 t.val) := hab₃.sub hac
    have he := integral_congr_ae (hz.filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl)))
    rw [integral_add hab₄ hbc, integral_sub hab₃ hac, integral_sub hab₂ hab,
      integral_add hab₁ hc, integral_add ha hb] at he
    simpa only [integral_zero, integral_const_mul, bracketDensityPrimitive] using he
  have hD2 : Martingale (fun t ω => (D t ω)^2) ℱ μ := by
    apply (((hQII.add hQJJ).add hQKK).sub (hQIJ.smul (2 : ℝ)) |>.sub
      (hQIK.smul (2 : ℝ)) |>.add (hQJK.smul (2 : ℝ))).congr
        (fun t => (hD.stronglyAdapted t).pow 2)
    intro t
    filter_upwards [hprimitive t] with ω hω
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, D]
    linear_combination -hω
  have hz : ∀ᵐ ω ∂μ, ∀ t, D t ω = 0 := by
    apply martingales_eq_of_common_compensator μ ℱ D (fun _ _ => 0) (fun _ _ => 0)
    · simpa only [sub_zero] using hD2
    · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      change Martingale (0 : Icc (0 : ℝ) d.T → Ω → ℝ) ℱ μ
      exact martingale_zero (E := ℝ) ℱ μ
    · simp only [mul_zero, sub_zero]
      change Martingale (0 : Icc (0 : ℝ) d.T → Ω → ℝ) ℱ μ
      exact martingale_zero (E := ℝ) ℱ μ
    · exact hD0
    · exact ae_of_all _ hDc
    · exact ae_of_all _ (fun _ => continuous_const)
  filter_upwards [hz] with ω hω t
  exact sub_eq_zero.mp (by simpa only [D, sub_sub] using hω t)

end LSV.OriginalLSVCoefficientValues
