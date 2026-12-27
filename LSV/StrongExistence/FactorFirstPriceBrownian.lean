/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FactorFirstRotation

/-! Reconstruction of the correlated price noise from the factor-first pair. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- Combine the two orthogonal Brownian drivers with their unit-vector
coefficients. The resulting price driver has the two actual cross clocks
needed to split its stochastic integrals. -/
theorem exists_price_brownian_of_factor_first
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (B U ρ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B)
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hBU : Martingale (fun t w => B t w*U t w) ℱ μ)
    (hρ : IsStronglyProgressive ℱ ρ) (hr : ∀ t w, |ρ t w| ≤ 1) :
    ∃ A : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t) ∧
      Martingale (fun t w => A w t*B t w - d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le ρ) t w) ℱ μ ∧
      Martingale (fun t w => A w t*U t w - d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun t w => Real.sqrt (1-(ρ t w)^2))) t w) ℱ μ := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let g := fun t w => Real.sqrt (1-(ρ t w)^2)
  let F := d.progressiveRealExtension hT.le ρ
  let G := d.progressiveRealExtension hT.le g
  let one : ℝ → Ω → ℝ := fun _ _ => 1
  let zero : ℝ → Ω → ℝ := fun _ _ => 0
  have hg : IsStronglyProgressive ℱ g := fun t =>
    Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.sub ((hρ t).pow 2))
  have hsquare (t w) : (ρ t w)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hr t w) 2
  have hgb (t w) : |g t w| ≤ 1 := by
    change |Real.sqrt (1-(ρ t w)^2)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg (ρ t w)))).trans_eq Real.sqrt_one
  have hsum (s w) : (F s w)^2+(G s w)^2 = 1 := by
    dsimp only [F,G,progressiveRealExtension,g]
    rw [Real.sq_sqrt (sub_nonneg.mpr (hsquare _ _))]
    ring
  have hclock (t : Icc (0 : ℝ) d.T) (w : Ω) : d.bracketDensityPrimitive one t w = t.val := by
    simp [one,bracketDensityPrimitive,t.2.1]
  have h1i : Integrable (fun z : Ω × ℝ => one z.2 z.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) := integrable_const 1
  have h0i : Integrable (fun z : Ω × ℝ => zero z.2 z.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) := integrable_const 0
  have h1n : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ one z.2 z.1 :=
    ae_of_all _ (fun _ => zero_le_one)
  have hBq : Martingale (fun t w => (B t w)^2-d.bracketDensityPrimitive one t w) ℱ μ := by
    simpa only [hclock] using hB.square_martingale
  have hUq : Martingale (fun t w => (U t w)^2-d.bracketDensityPrimitive one t w) ℱ μ := by
    simpa only [hclock] using hU.square_martingale
  have hBU₀ : Martingale (fun t w => B t w*U t w-d.bracketDensityPrimitive zero t w) ℱ μ := by
    simpa [zero,bracketDensityPrimitive] using hBU
  have hUB₀ : Martingale (fun t w => U t w*B t w-d.bracketDensityPrimitive zero t w) ℱ μ := by
    simpa only [mul_comm (U _ _) (B _ _)] using hBU₀
  obtain ⟨J,_,hJM,hJI,hJQ⟩ := d.exists_variableBracket_integral_ae_continuous_driver
    hT μ ℱ B hB.martingale one measurable_const h1i h1n hBq hB.memLp_two
    (ae_of_all _ hBc) ρ hρ 1 zero_le_one hr
  obtain ⟨K,_,hKM,hKI,hKQ⟩ := d.exists_variableBracket_integral_ae_continuous_driver
    hT μ ℱ U hU.martingale one measurable_const h1i h1n hUq hU.memLp_two
    (ae_of_all _ hUc) g hg 1 zero_le_one hgb
  rw [hcomplete] at hJM hJI hJQ hKM hKI hKQ
  let A (w : Ω) := J w+K w
  have hAM : Martingale (fun t w => A w t) ℱ μ := hJM.add hKM
  have hA₀ : (fun w => A w ⊥) =ᵐ[μ] 0 := by
    filter_upwards [hJI.initial_zero,hKI.initial_zero] with w hJ hK
    change J w ⊥ + K w ⊥ = 0
    simp only [hJ,hK,Pi.zero_apply,zero_add]
  have hJK := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ B U one one zero
    hB.martingale hU.martingale measurable_const measurable_const measurable_const h1i h1i h0i h1n h1n
    hBq hUq hBU₀ hB.memLp_two hU.memLp_two ρ g (fun t w => J w t) (fun t w => K w t)
    hρ hg 1 1 zero_le_one zero_le_one hr hgb hJI hKI hJM hKM
  rw [hcomplete] at hJK
  have hJK₀ : Martingale (fun t w => J w t*K w t) ℱ μ := by
    simpa [zero] using hJK
  have hFs (t : Icc (0 : ℝ) d.T) (w : Ω) :
      (∫ s in Ioc 0 t.val,(F s w)^2) + (∫ s in Ioc 0 t.val,(G s w)^2) = t.val := by
    have hi (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ s, |f s| ≤ 1) :
        IntegrableOn (fun s => (f s)^2) (Ioc 0 t.val) := by
      apply (integrable_const 1).mono' (hf.pow_const 2).aestronglyMeasurable
      apply ae_of_all
      intro s
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb s) 2
    have he (f : Icc (0 : ℝ) d.T → Ω → ℝ) (hf : IsStronglyProgressive ℱ f) :
        Measurable (fun s => d.progressiveRealExtension hT.le f s w) :=
      (d.progressiveRealExtension_measurable hT.le ℱ f hf).comp (measurable_id.prodMk measurable_const)
    rw [← integral_add (hi _ (he ρ hρ) (fun s => hr _ _)) (hi _ (he g hg) (fun s => hgb _ _))]
    exact (integral_congr_ae (ae_of_all _ (fun s => hsum s w))).trans (hclock t w)
  have hAQ : Martingale (fun t w => (A w t)^2-t.val) ℱ μ := by
    convert (hJQ.add hKQ).add (hJK₀.smul (2:ℝ)) using 1
    funext t w
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one,mul_one,A,ContinuousMap.add_apply]
    have he := hFs t w
    change (J w t + K w t)^2-t.val =
      ((J w t)^2-∫s in Ioc 0 t.val,(F s w)^2) +
      ((K w t)^2-∫s in Ioc 0 t.val,(G s w)^2) + 2*(J w t*K w t)
    linear_combination he
  have hx (D E : Icc (0 : ℝ) d.T → Ω → ℝ) (hD : FiniteHorizonBrownian d.T hT.le μ ℱ D)
      (hE : FiniteHorizonBrownian d.T hT.le μ ℱ E) (ζ : ℝ → Ω → ℝ)
      (hm : Measurable (fun z : ℝ × Ω => ζ z.1 z.2))
      (hi : Integrable (fun z : Ω × ℝ => ζ z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
      (hDE : Martingale (fun t w => D t w*E t w-d.bracketDensityPrimitive ζ t w) ℱ μ)
      (r : Icc (0 : ℝ) d.T → Ω → ℝ) (hr : IsStronglyProgressive ℱ r)
      (hb : ∀ t w, |r t w| ≤ 1) (X : Icc (0 : ℝ) d.T → Ω → ℝ)
      (hX : Martingale X ℱ μ)
      (hI : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ D one
        (d.progressiveRealExtension hT.le r) X) :
      Martingale (fun t w => X t w*E t w-d.bracketDensityPrimitive
        (fun s w => d.progressiveRealExtension hT.le r s w*ζ s w) t w) ℱ μ := by
    have hEi := d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ E one hE.memLp_two hE.zero_ae
    have h := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ D E one one ζ
      hD.martingale hE.martingale measurable_const measurable_const hm h1i h1i hi h1n h1n
      (by simpa only [hclock] using hD.square_martingale)
      (by simpa only [hclock] using hE.square_martingale) hDE hD.memLp_two hE.memLp_two
      r (fun _ _ => 1) X E hr (fun _ => stronglyMeasurable_const)
      1 1 zero_le_one zero_le_one hb (fun _ _ => by norm_num) hI hEi hX hE.martingale
    rw [hcomplete] at h
    simpa only [progressiveRealExtension,bracketDensityPrimitive,mul_one] using h
  have hJB := hx B B hB hB one measurable_const h1i
    (by simpa only [pow_two] using hBq) ρ hρ hr _ hJM hJI
  have hKU := hx U U hU hU one measurable_const h1i
    (by simpa only [pow_two] using hUq) g hg hgb _ hKM hKI
  have hJU := hx B U hB hU zero measurable_const h0i hBU₀ ρ hρ hr _ hJM hJI
  have hKB := hx U B hU hB zero measurable_const h0i hUB₀ g hg hgb _ hKM hKI
  refine ⟨A,d.finiteHorizonBrownian_of_continuous_unit_clock hT μ ℱ _ hAM
    (fun w => (A w).continuous) hA₀ hAQ,?_,?_⟩
  · convert hJB.add hKB using 1
    funext t w
    simp only [one,zero,mul_one,mul_zero,bracketDensityPrimitive,integral_zero,sub_zero,
      Pi.add_apply,A,ContinuousMap.add_apply]
    ring
  · convert hJU.add hKU using 1
    funext t w
    simp only [one,zero,mul_one,mul_zero,bracketDensityPrimitive,integral_zero,sub_zero,
      Pi.add_apply,A,ContinuousMap.add_apply,g]
    ring

end LSV.OriginalLSVCoefficientValues
