/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedBoundedCrossCompensator
import LSV.LocalizedIntegralUnitField
import LSV.LocalizedVariableBracketContinuous
import LSV.StrongExistence.FactorFirstCovariance
import LSV.StrongExistence.OrthogonalBrownianIncrements

/-! The factor-first Brownian rotation on the original probability space. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LSV.OriginalLSVCoefficientValues

/-- Rotate the given correlated Brownian drivers by two genuine stochastic
integrals. The factor driver (B) retains its original paths. The two
new coordinates have jointly independent increments relative to the given
past and zero cross compensator. -/
theorem exists_factor_first_rotation
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W B ρ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B)
    (hWc : ∀ ω, Continuous (W · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : IsStronglyProgressive ℱ ρ) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hgap : ∀ t ω, |ρ t ω| ≤ r)
    (hWB : Martingale (fun t ω => W t ω * B t ω -
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω) ℱ μ)
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ) :
    let a := fun t ω => 1 / Real.sqrt (1 - (ρ t ω)^2)
    let b := fun t ω => -ρ t ω / Real.sqrt (1 - (ρ t ω)^2)
    ∃ A C : Ω → C(Icc (0 : ℝ) d.T, ℝ), Measurable A ∧ Measurable C ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W (fun _ _ => 1)
        (d.progressiveRealExtension hT.le a) (fun t ω => A ω t) ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ B (fun _ _ => 1)
        (d.progressiveRealExtension hT.le b) (fun t ω => C ω t) ∧
      let U := fun t ω => A ω t + C ω t
      FiniteHorizonBrownian d.T hT.le μ ℱ U ∧
      Martingale (fun t ω => B t ω * U t ω) ℱ μ ∧
      Martingale (fun t ω => W t ω * U t ω - d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun t ω => Real.sqrt (1 - (ρ t ω)^2))) t ω) ℱ μ ∧
      ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let X := fun ω => (B t ω - B s ω, U t ω - U s ω)
        let v : ℝ≥0 := ⟨t.val - s.val, sub_nonneg.mpr hst⟩
        Indep (ℱ s) (MeasurableSpace.comap X inferInstance) μ ∧
          HasLaw X ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ := by
  let a := fun t ω => 1 / Real.sqrt (1 - (ρ t ω)^2)
  let b := fun t ω => -ρ t ω / Real.sqrt (1 - (ρ t ω)^2)
  let g := Real.sqrt (1 - r^2)
  let K := 1 / g
  let F := d.progressiveRealExtension hT.le a
  let G := d.progressiveRealExtension hT.le b
  let R := d.progressiveRealExtension hT.le ρ
  have ha : IsStronglyProgressive ℱ a := by
    intro t
    have hm : Measurable (fun x : ℝ => 1 / Real.sqrt (1 - x^2)) := by fun_prop
    exact (hm.comp (hρ t).measurable).stronglyMeasurable
  have hb : IsStronglyProgressive ℱ b := by
    intro t
    have hm : Measurable (fun x : ℝ => -x / Real.sqrt (1 - x^2)) := by fun_prop
    exact (hm.comp (hρ t).measurable).stronglyMeasurable
  have hgr : ∀ t ω, 0 < g ∧ g ≤ Real.sqrt (1 - (ρ t ω)^2) :=
    fun t ω => factor_first_rotation_gap _ _ hr hr₁ (hgap t ω)
  have hg : 0 < g := (factor_first_rotation_gap 0 r hr hr₁ (by simpa using hr)).1
  have hK : 0 ≤ K := one_div_nonneg.mpr hg.le
  have hab (t ω) : |a t ω| ≤ K := by
    have hpos := hg.trans_le (hgr t ω).2
    simpa only [a, abs_div, abs_one, abs_of_pos hpos] using
      one_div_le_one_div_of_le hg (hgr t ω).2
  have hbb (t ω) : |b t ω| ≤ K := by
    have hpos := hg.trans_le (hgr t ω).2
    rw [show b t ω = -ρ t ω / Real.sqrt (1 - (ρ t ω)^2) from rfl, abs_div, abs_neg,
      abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right ((hgap t ω).trans hr₁.le) hpos.le).trans
      (one_div_le_one_div_of_le hg (hgr t ω).2)
  have hRm : Measurable (fun w : ℝ × Ω => R w.1 w.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ ρ hρ
  have hFm : Measurable (fun w : ℝ × Ω => F w.1 w.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ a ha
  have hGm : Measurable (fun w : ℝ × Ω => G w.1 w.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ b hb
  have hFb (s ω) : |F s ω| ≤ K := hab _ _
  have hGb (s ω) : |G s ω| ≤ K := hbb _ _
  have hRb (s ω) : |R s ω| ≤ r := hgap _ _
  have hRi : Integrable (fun w : Ω × ℝ => R w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) := by
    apply (integrable_const r).mono' (hRm.comp measurable_swap).aestronglyMeasurable
    exact ae_of_all _ (fun w => hRb w.2 w.1)
  have h1i : Integrable (fun _ : Ω × ℝ => (1 : ℝ)) (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    integrable_const 1
  have h1n : ∀ᵐ w ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ (1 : ℝ) :=
    ae_of_all _ (fun _ => zero_le_one)
  have hclock (t : Icc (0 : ℝ) d.T) (ω : Ω) :
      d.bracketDensityPrimitive (fun _ _ => 1) t ω = t.val := by
    simp [bracketDensityPrimitive, t.property.1]
  have hWQ : Martingale (fun t ω => (W t ω)^2 -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [hclock] using hW.square_martingale
  have hBQ : Martingale (fun t ω => (B t ω)^2 -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [hclock] using hB.square_martingale
  obtain ⟨A, hAm, hAM, hAI, hAQ⟩ := d.exists_variableBracket_integral_ae_continuous_driver
    hT μ ℱ W hW.martingale (fun _ _ => 1) measurable_const h1i h1n hWQ hW.memLp_two
    (ae_of_all _ hWc) a ha K hK hab
  obtain ⟨C, hCm, hCM, hCI, hCQ⟩ := d.exists_variableBracket_integral_ae_continuous_driver
    hT μ ℱ B hB.martingale (fun _ _ => 1) measurable_const h1i h1n hBQ hB.memLp_two
    (ae_of_all _ hBc) b hb K hK hbb
  rw [hcomplete] at hAM hAI hAQ hCM hCI hCQ
  let A' := fun t ω => A ω t
  let C' := fun t ω => C ω t
  let U := fun t ω => A' t ω + C' t ω
  have hUM : Martingale U ℱ μ := hAM.add hCM
  have hUc (ω) : Continuous (U · ω) := (A ω).continuous.add (C ω).continuous
  have hU0 : U ⊥ =ᵐ[μ] 0 := by
    filter_upwards [hAI.initial_zero, hCI.initial_zero] with ω hA hC
    change A' ⊥ ω + C' ⊥ ω = 0
    rw [show A' ⊥ ω = 0 from hA, show C' ⊥ ω = 0 from hC, add_zero]
  have hAC := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ W B
    (fun _ _ => 1) (fun _ _ => 1) R hW.martingale hB.martingale
    measurable_const measurable_const hRm h1i h1i hRi h1n h1n hWQ hBQ hWB
    hW.memLp_two hB.memLp_two a b A' C' ha hb K K hK hK hab hbb hAI hCI hAM hCM
  have hBI : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ B (fun _ _ => 1)
      (d.progressiveRealExtension hT.le (fun _ _ => 1)) B :=
    d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ B _ hB.memLp_two hB.zero_ae
  have hAB := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ W B
    (fun _ _ => 1) (fun _ _ => 1) R hW.martingale hB.martingale
    measurable_const measurable_const hRm h1i h1i hRi h1n h1n hWQ hBQ hWB
    hW.memLp_two hB.memLp_two a (fun _ _ => 1) A' B ha (fun _ => stronglyMeasurable_const)
    K 1 hK zero_le_one hab (fun _ _ => by norm_num) hAI hBI hAM hB.martingale
  have hBB : Martingale (fun t ω => B t ω * B t ω -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [pow_two] using hBQ
  have hCB := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ B B
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) hB.martingale hB.martingale
    measurable_const measurable_const measurable_const h1i h1i h1i h1n h1n hBQ hBQ hBB
    hB.memLp_two hB.memLp_two b (fun _ _ => 1) C' B hb (fun _ => stronglyMeasurable_const)
    K 1 hK zero_le_one hbb (fun _ _ => by norm_num) hCI hBI hCM hB.martingale
  have hWI : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W (fun _ _ => 1)
      (d.progressiveRealExtension hT.le (fun _ _ => 1)) W :=
    d.unitField_isUniformGridBracketDensityIntegral hT μ ℱ W _ hW.memLp_two hW.zero_ae
  have hWW : Martingale (fun t ω => W t ω * W t ω -
      d.bracketDensityPrimitive (fun _ _ => 1) t ω) ℱ μ := by
    simpa only [pow_two] using hWQ
  have hBW : Martingale (fun t ω => B t ω * W t ω - d.bracketDensityPrimitive R t ω) ℱ μ := by
    convert hWB using 1
    funext t ω
    rw [mul_comm (B t ω)]
  have hAW := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ W W
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) hW.martingale hW.martingale
    measurable_const measurable_const measurable_const h1i h1i h1i h1n h1n hWQ hWQ hWW
    hW.memLp_two hW.memLp_two a (fun _ _ => 1) A' W ha (fun _ => stronglyMeasurable_const)
    K 1 hK zero_le_one hab (fun _ _ => by norm_num) hAI hWI hAM hW.martingale
  have hCW := d.boundedBracketIntegrals_actual_cross_compensator hT μ ℱ B W
    (fun _ _ => 1) (fun _ _ => 1) R hB.martingale hW.martingale
    measurable_const measurable_const hRm h1i h1i hRi h1n h1n hBQ hWQ hBW
    hB.memLp_two hW.memLp_two b (fun _ _ => 1) C' W hb (fun _ => stronglyMeasurable_const)
    K 1 hK zero_le_one hbb (fun _ _ => by norm_num) hCI hWI hCM hW.martingale
  rw [hcomplete] at hAC hAB hCB hAW hCW
  have hlocal (t : Icc (0 : ℝ) d.T) (ω : Ω) (f : ℝ × Ω → ℝ) (hf : Measurable f)
      (c : ℝ) (hc : ∀ s, |f (s, ω)| ≤ c) :
      IntegrableOn (fun s => f (s, ω)) (Ioc 0 t.val) := by
    have hm : Measurable (fun s : ℝ => f (s, ω)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    exact (integrable_const c).mono' hm.aestronglyMeasurable (ae_of_all _ hc)
  have hcancel (s ω) : (F s ω)^2 + 2 * F s ω * G s ω * R s ω + (G s ω)^2 = 1 ∧
      F s ω * R s ω + G s ω = 0 :=
    factor_first_orthogonal_density _ ((hRb s ω).trans_lt hr₁)
  have hsumQ (t : Icc (0 : ℝ) d.T) (ω : Ω) :
      (∫ s in Ioc 0 t.val, (F s ω)^2) + (∫ s in Ioc 0 t.val, (G s ω)^2) +
        2 * (∫ s in Ioc 0 t.val, F s ω * G s ω * R s ω) = t.val := by
    have hiF : IntegrableOn (fun s => (F s ω)^2) (Ioc 0 t.val) := hlocal t ω _ (hFm.pow_const 2) (K^2) (fun s => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFb s ω) _)
    have hiG : IntegrableOn (fun s => (G s ω)^2) (Ioc 0 t.val) := hlocal t ω _ (hGm.pow_const 2) (K^2) (fun s => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGb s ω) _)
    have hiX : IntegrableOn (fun s => F s ω * G s ω * R s ω) (Ioc 0 t.val) :=
      hlocal t ω _ ((hFm.mul hGm).mul hRm) (K * K * r) (fun s => by
      change |F s ω * G s ω * R s ω| ≤ _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hFb s ω) (hGb s ω) (abs_nonneg _) hK)
        (hRb s ω) (abs_nonneg _) (mul_nonneg hK hK))
    have hiSum : IntegrableOn (fun s => (F s ω)^2 + (G s ω)^2) (Ioc 0 t.val) :=
      hiF.add hiG
    have hiTwo : IntegrableOn (fun s => 2 * (F s ω * G s ω * R s ω)) (Ioc 0 t.val) :=
      hiX.const_mul 2
    rw [← integral_const_mul, ← integral_add hiF hiG, ← integral_add hiSum hiTwo]
    change (∫ s in Ioc 0 t.val, (F s ω)^2 + (G s ω)^2 + 2 * (F s ω * G s ω * R s ω)) =
      t.val
    calc
      _ = ∫ s in Ioc 0 t.val, (1 : ℝ) := by
        apply integral_congr_ae (ae_of_all _ (fun s => ?_))
        linarith only [(hcancel s ω).1]
      _ = t.val := hclock t ω
  have hsumB (t : Icc (0 : ℝ) d.T) (ω : Ω) :
      (∫ s in Ioc 0 t.val, F s ω * R s ω) + (∫ s in Ioc 0 t.val, G s ω) = 0 := by
    have hiX : IntegrableOn (fun s => F s ω * R s ω) (Ioc 0 t.val) :=
      hlocal t ω _ (hFm.mul hRm) (K * r) fun s => by
      change |F s ω * R s ω| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hFb s ω) (hRb s ω) (abs_nonneg _) hK
    rw [← integral_add hiX (hlocal t ω _ hGm K (fun s => hGb s ω))]
    exact (integral_congr_ae (ae_of_all _ (fun s => (hcancel s ω).2))).trans (integral_zero ℝ ℝ)
  have hUQ : Martingale (fun t ω => (U t ω)^2 - t.val) ℱ μ := by
    convert (hAQ.add hCQ).add (hAC.smul (2 : ℝ)) using 1
    funext t ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, U, A', C']
    change (A ω t + C ω t)^2 - t.val =
      (A ω t)^2 - (∫ s in Ioc 0 t.val, (F s ω)^2) +
      ((C ω t)^2 - (∫ s in Ioc 0 t.val, (G s ω)^2)) +
      2 * (A ω t * C ω t - (∫ s in Ioc 0 t.val, F s ω * G s ω * R s ω))
    linear_combination hsumQ t ω
  have hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ := by
    convert hAB.add hCB using 1
    funext t ω
    simp only [progressiveRealExtension, Pi.add_apply, mul_one, U, A', C']
    change B t ω * (A ω t + C ω t) =
      A ω t * B t ω - (∫ s in Ioc 0 t.val, F s ω * R s ω) +
      (C ω t * B t ω - (∫ s in Ioc 0 t.val, G s ω))
    linear_combination hsumB t ω
  let S := d.progressiveRealExtension hT.le (fun t ω => Real.sqrt (1 - (ρ t ω)^2))
  have hsumW (t : Icc (0 : ℝ) d.T) (ω : Ω) :
      (∫ s in Ioc 0 t.val, F s ω) + (∫ s in Ioc 0 t.val, G s ω * R s ω) =
        d.bracketDensityPrimitive S t ω := by
    have hiX : IntegrableOn (fun s => G s ω * R s ω) (Ioc 0 t.val) :=
      hlocal t ω _ (hGm.mul hRm) (K * r) fun s => by
        change |G s ω * R s ω| ≤ _
        rw [abs_mul]
        exact mul_le_mul (hGb s ω) (hRb s ω) (abs_nonneg _) hK
    rw [← integral_add (hlocal t ω _ hFm K (fun s => hFb s ω)) hiX]
    apply integral_congr_ae (ae_of_all _ (fun s => ?_))
    change 1 / S s ω + -R s ω / S s ω * R s ω = S s ω
    have hz : 0 < S s ω := hg.trans_le (hgr _ _).2
    have hs : (S s ω)^2 = 1 - (R s ω)^2 := by
      exact Real.sq_sqrt (Real.sqrt_pos.mp hz).le
    field_simp
    linarith only [hs]
  have hWU : Martingale (fun t ω => W t ω * U t ω - d.bracketDensityPrimitive S t ω) ℱ μ := by
    convert hAW.add hCW using 1
    funext t ω
    simp only [progressiveRealExtension, Pi.add_apply, mul_one, U, A', C']
    change W t ω * (A ω t + C ω t) - d.bracketDensityPrimitive S t ω =
      A ω t * W t ω - (∫ s in Ioc 0 t.val, F s ω) +
      (C ω t * W t ω - (∫ s in Ioc 0 t.val, G s ω * R s ω))
    linear_combination hsumW t ω
  exact ⟨A, C, hAm, hCm, hAI, hCI,
    d.finiteHorizonBrownian_of_continuous_unit_clock hT μ ℱ U hUM hUc hU0 hUQ, hBU, hWU,
    d.orthogonal_unit_clock_vector_increment hT μ ℱ B U hB.martingale hUM hBc hUc
      hB.zero_ae hU0 hB.square_martingale hUQ hBU⟩

end LSV.OriginalLSVCoefficientValues
