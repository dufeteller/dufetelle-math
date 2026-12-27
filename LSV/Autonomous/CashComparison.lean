/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedPriceComparison
import LSV.StrongExistence.FixedMomentPriceFirstRotation

/-!
# Stopped price comparison without specifying the equation of the factor

This specializes the comparison in SpecifiedPriceComparison to the first
Brownian driver. It only uses the common factor *after* comparing prices.
The zero integral construction follows FixedMomentPriceFirstRotation.
-/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

def HasCashIntegral (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (c : ℝ × (ℝ × ℝ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (B : Icc (0 : ℝ) d.T → Ω → ℝ) : Prop :=
  ∃ J : Ω → C(Icc (0 : ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
      (d.progressiveRealExtension hT (fun t ω => c (t.val, X ω t))) J ∧
    ∀ᵐ ω ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      Real.exp (X ω t).1 = Real.exp (X ω ⟨0, le_rfl, hT⟩).1 + J ω t

private theorem brownian_zero_local_integral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w)) :
    ∃ J : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (fun _ _ => 0) J ∧
        ∀ᵐ w ∂μ, ∀ t, J w t = 0 := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let τ : Icc (0 : ℝ) d.T := ⟨d.T,hT.le,le_rfl⟩
  let O : Icc (0 : ℝ) d.T → Ω → ℝ := fun _ _ => 0
  have hp : IsStronglyProgressive ℱ O := fun _ => stronglyMeasurable_const
  obtain ⟨J,hJ⟩ := d.brownian_exists_continuous_local_unitClockIntegral_of_ae (hT := hT)
    μ ℱ W O hW hWc hp (ae_of_all _ (fun _ => by simp [O,progressiveRealExtension]))
  rw [hc] at hJ
  obtain ⟨_,_,hQ⟩ := d.finite_scalar_integral_at_bounded_stop (hT := hT)
    hc W O hW hWc hp J hJ (fun _ => τ) (isStoppingTime_const ℱ _) 0 le_rfl
    (ae_of_all _ (fun _ _ => by simp [O,progressiveRealExtension]))
  have hQ' : Martingale (fun t w => (J w t)^2) ℱ μ := by
    have ht (t : Icc (0 : ℝ) d.T) : min t τ = t := min_eq_left t.2.2
    simpa [ht, O,progressiveRealExtension,stoppedBracketDensity] using hQ
  have hpoint (t : Icc (0 : ℝ) d.T) : ∀ᵐ w ∂μ, J w t = 0 := by
    have hmean := hQ'.setIntegral_eq (show t₀ ≤ t from t.2.1) MeasurableSet.univ
    have hJ₀ : (∫ w, (J w t₀)^2 ∂μ) = 0 := by
      calc
        _ = ∫ _ : Ω, (0 : ℝ) ∂μ := ?_
        _ = 0 := integral_zero Ω ℝ
      apply integral_congr_ae
      filter_upwards [hJ.initial_zero] with w hw
      rw [show t₀ = ⊥ from rfl,hw]
      norm_num
    simp only [Measure.restrict_univ, hJ₀] at hmean
    have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun w => sq_nonneg (J w t)))
      (hQ'.integrable t)).1 hmean.symm
    exact hz.mono (fun _ hw => sq_eq_zero_iff.mp hw)
  refine ⟨J,hJ,ae_all_eq_of_continuous μ (fun w t => J w t) (fun _ _ => 0) ?_ hpoint⟩
  exact ae_of_all _ (fun w => ⟨(J w).continuous,continuous_const⟩)

/-- On an exhausting sequence subordinate to any prescribed exhausting
localization, the difference of the two exponential prices is a martingale
with its exact common-driver bracket density. -/
theorem HasCashIntegral.exists_stopped_price_difference
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ × (ℝ × ℝ) → ℝ) (hcm : Measurable c) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (hX : d.HasCashIntegral hT.le c μ ℱ X B)
    (hY : d.HasCashIntegral hT.le c μ ℱ Y B)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT.le⟩ = Y ω ⟨0, le_rfl, hT.le⟩)
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω))
    (hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T) :
    let a := fun (t : Icc (0 : ℝ) d.T) z => c (t.val,z)
    let b := fun (t : Icc (0 : ℝ) d.T) z => (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ)) (t.val,z)
    ∃ τ : ℕ → Ω → Icc (0 : ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0 : ℝ) d.T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (τ · ω)) ∧ (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n ω).val = d.T) ∧
      (∀ n ω, τ n ω ≤ χ n ω) ∧ ∀ n,
        let q := d.stoppedBracketDensity (fun s ω =>
          let t := scalarTimeClamp d.T hT.le s
          (a t (X ω t) - a t (Y ω t))^2 + (b t (X ω t) - b t (Y ω t))^2) (τ n)
        let D := fun t ω => Real.exp (X ω (min t (τ n ω))).1 - Real.exp (Y ω (min t (τ n ω))).1
        Measurable (fun w : Ω × ℝ => q w.2 w.1) ∧
          Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
          Martingale D ℱ μ ∧
          Martingale (fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω) ℱ μ := by
  intro a b
  obtain ⟨J₁, hJ₁, hE₁⟩ := hX
  obtain ⟨J₂, hJ₂, hE₂⟩ := hY
  obtain ⟨K₁,hK₁,hz₁⟩ := brownian_zero_local_integral (d := d) (hT := hT) hc U hU hUc
  obtain ⟨K₂,hK₂,hz₂⟩ := brownian_zero_local_integral (d := d) (hT := hT) hc U hU hUc
  have hprog (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
      (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      IsStronglyProgressive ℱ (fun t ω => f (t.val, Z ω t)) := by
    have hZ := hZa.isStronglyProgressive_of_continuous (fun ω => (Z ω).continuous)
    intro t
    have he : @Measurable (Iic t × Ω) (ℝ × ℝ)
      (Subtype.instMeasurableSpace.prod (ℱ t)) inferInstance (fun w => Z w.2 w.1.1) := (hZ t).measurable
    have ht : @Measurable (Iic t × Ω) ℝ
      (Subtype.instMeasurableSpace.prod (ℱ t)) inferInstance (fun w => w.1.1.val) :=
      measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
    exact (hf.comp (ht.prodMk he)).stronglyMeasurable
  have ha (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      IsStronglyProgressive ℱ (fun t ω => a t (Z ω t)) :=
    hprog _ hcm Z hZa
  have hb (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      IsStronglyProgressive ℱ (fun t ω => b t (Z ω t)) :=
    hprog _ (measurable_const (a := (0 : ℝ))) Z hZa
  have hsa (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :
      StronglyAdapted ℱ (fun t ω => Real.exp (Z ω t).1) :=
    fun t => (Real.continuous_exp.comp continuous_fst).comp_stronglyMeasurable (hZa t)
  have hsc (Z : Ω → VectorPath d.T) (ω : Ω) : Continuous (fun t => Real.exp (Z ω t).1) :=
    (Real.continuous_exp.comp continuous_fst).comp (Z ω).continuous
  have hE : ∀ᵐ ω ∂μ, ∀ t, Real.exp (X ω t).1 - Real.exp (Y ω t).1 =
      (J₁ ω t - J₂ ω t) + (K₁ ω t - K₂ ω t) := by
    filter_upwards [hE₁, hE₂, hinit,hz₁,hz₂] with ω hx hy hi hz hz' t
    rw [hx t, hy t, hi,hz t,hz' t]
    ring
  obtain ⟨τ, hτ, hm, he, hle, hQ⟩ := d.exists_local_price_difference_compensators hT μ ℱ hc
    B U (fun t ω => a t (X ω t)) (fun t ω => a t (Y ω t)) (fun t ω => b t (X ω t)) (fun t ω => b t (Y ω t))
    (fun t ω => Real.exp (X ω t).1) (fun t ω => Real.exp (Y ω t).1)
    hB hU hBc hUc hBU (ha X hXa) (ha Y hYa) (hb X hXa) (hb Y hYa) (hsa X hXa) (hsa Y hYa)
    (hsc X) (hsc Y) J₁ J₂ K₁ K₂ hJ₁ hJ₂ hK₁ hK₂ hE χ hχ hχm hχe
  refine ⟨τ, hτ, hm, he, hle, fun n => ?_⟩
  have hma (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :=
    d.progressiveRealExtension_measurable hT.le ℱ _ (ha Z hZa)
  have hmb (Z : Ω → VectorPath d.T) (hZa : StronglyAdapted ℱ (fun t ω => Z ω t)) :=
    d.progressiveRealExtension_measurable hT.le ℱ _ (hb Z hZa)
  let variance := fun (s : ℝ) (ω : Ω) =>
    let t := scalarTimeClamp d.T hT.le s
    (a t (X ω t) - a t (Y ω t))^2 + (b t (X ω t) - b t (Y ω t))^2
  have hmvar : Measurable (fun w : ℝ × Ω => variance w.1 w.2) :=
    (((hma X hXa).sub (hma Y hYa)).pow_const 2).add
    (((hmb X hXa).sub (hmb Y hYa)).pow_const 2)
  refine ⟨(d.stoppedBracketDensity_measurable variance hmvar (τ n)
    (d.finite_stoppingTime_measurable ℱ (τ n) (hτ n))).comp measurable_swap, ?_⟩
  have hcoeff : (fun s ω => ((d.progressiveRealExtension hT.le (fun t ω => a t (X ω t)) s ω -
      d.progressiveRealExtension hT.le (fun t ω => a t (Y ω t)) s ω)^2 +
      (d.progressiveRealExtension hT.le (fun t ω => b t (X ω t)) s ω -
      d.progressiveRealExtension hT.le (fun t ω => b t (Y ω t)) s ω)^2) *
      d.stoppedBracketDensity (fun _ _ => 1) (τ n) s ω) = d.stoppedBracketDensity (fun s ω =>
        let t := scalarTimeClamp d.T hT.le s
        (a t (X ω t) - a t (Y ω t))^2 + (b t (X ω t) - b t (Y ω t))^2) (τ n) := by
    classical
    funext s ω
    by_cases h : s ∈ Iic (τ n ω).val <;> simp [stoppedBracketDensity, progressiveRealExtension, h]
  have hcoeff' := congrArg (fun (f : ℝ → Ω → ℝ) (w : Ω × ℝ) => f w.2 w.1) hcoeff
  dsimp only at hcoeff'
  simpa only [hcoeff, hcoeff'] using hQ n

/-- The diagonal conclusion for two solutions of the same price-first
law, once the common factor and the localized bound (15.11) are available.
The spatial localization can also include exit from the factor interval. -/
theorem HasCashIntegral.ae_eq_of_price_bracket_budget
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ × (ℝ × ℝ) → ℝ) (hcm : Measurable c) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (hX : d.HasCashIntegral hT.le c μ ℱ X B)
    (hY : d.HasCashIntegral hT.le c μ ℱ Y B)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT.le⟩ = Y ω ⟨0, le_rfl, hT.le⟩)
    (hfactor : ∀ᵐ ω ∂μ, ∀ t, (X ω t).2 = (Y ω t).2)
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω))
    (hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T)
    (hχX : ∀ n ω, χ n ω ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (X ω))
    (hχY : ∀ n ω, χ n ω ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (Y ω))
    (hbudget :
      let a := fun (t : Icc (0 : ℝ) d.T) z => c (t.val,z)
      let b := fun (t : Icc (0 : ℝ) d.T) z => (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ)) (t.val,z)
      ∀ (n : ℕ) (s t : Icc (0 : ℝ) d.T), 0 < s.val → s ≤ t → ∃ G : Ω × ℝ → ℝ,
        Integrable G (μ.prod (volume.restrict (Ioc s.val t.val))) ∧
          ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc s.val t.val)),
            0 ≤ G w ∧ (w.2 ≤ (χ n w.1).val →
              let u := scalarTimeClamp d.T hT.le w.2
              (a u (X w.1 u) - a u (Y w.1 u))^2 + (b u (X w.1 u) - b u (Y w.1 u))^2 ≤
                |Real.exp (X w.1 u).1 - Real.exp (Y w.1 u).1| * G w)) :
    X =ᵐ[μ] Y := by
  obtain ⟨τ, hτ, -, hτend, hle, hQ⟩ := hX.exists_stopped_price_difference (hT := hT) c hcm μ ℱ hc X Y hXa hYa
    B U hB hU hBc hUc hBU hY hinit χ hχ hχm hχe
  have hz (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t,
      Real.exp (X ω (min t (τ n ω))).1 - Real.exp (Y ω (min t (τ n ω))).1 = 0 := by
    obtain ⟨hqm, hqi, hM, hMQ⟩ := hQ n
    refine d.stopped_price_difference_ae_eq_zero hT.le μ ℱ _ _ hM hMQ hqm hqi ?_
      (2 * Real.exp (n + 1 : ℝ)) (by positivity) ?_ ?_ ?_
    · intro ω
      exact (((Real.continuous_exp.comp continuous_fst).comp (X ω).continuous).sub
        ((Real.continuous_exp.comp continuous_fst).comp (Y ω).continuous)).comp
        (continuous_id.min continuous_const)
    · filter_upwards [hinit] with ω hi t
      exact WholeSpaceDensityCurve.stopped_exponential_difference_bounded hT.le _ (X ω) (Y ω) hi (τ n ω)
        ((hle n ω).trans (hχX n ω)) ((hle n ω).trans (hχY n ω)) t
    · filter_upwards [hinit] with ω hi
      rw [min_eq_left (show (⟨0, le_rfl, hT.le⟩ : Icc (0 : ℝ) d.T) ≤ τ n ω from (τ n ω).property.1), hi, sub_self]
    · intro s t hs hst
      obtain ⟨G, hGi, hG⟩ := hbudget n s t hs hst
      refine ⟨G, hGi, ?_⟩
      have hr : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc s.val t.val)), w.2 ∈ Ioc s.val t.val :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hr, hG] with w hw ⟨hG₀, hGb⟩
      let u := scalarTimeClamp d.T hT.le w.2
      have huv : u.val = w.2 := scalarTimeClamp_value d.T hT.le w.2
        ⟨s.property.1.trans hw.1.le, hw.2.trans t.property.2⟩
      by_cases halive : w.2 ∈ Iic (τ n w.1).val
      · have hmin : min u (τ n w.1) = u := by
          apply min_eq_left
          change u.val ≤ (τ n w.1).val
          rwa [huv]
        have hcap : w.2 ≤ (χ n w.1).val := (show w.2 ≤ (τ n w.1).val from halive).trans (hle n w.1)
        refine ⟨indicator_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) _, ?_, hG₀⟩
        rw [show min (scalarTimeClamp d.T hT.le w.2) (τ n w.1) = scalarTimeClamp d.T hT.le w.2 from hmin]
        simpa only [stoppedBracketDensity, indicator_of_mem halive] using hGb hcap
      · simp only [stoppedBracketDensity, indicator_of_notMem halive]
        exact ⟨le_rfl, mul_nonneg (abs_nonneg _) hG₀, hG₀⟩
  filter_upwards [ae_all_iff.2 hz, hτend, hfactor] with ω hω hωend hωfactor
  obtain ⟨N, hN⟩ := hωend
  apply ContinuousMap.ext
  intro t
  have ht : t ≤ τ N ω := by change t.val ≤ (τ N ω).val; rw [hN N le_rfl]; exact t.property.2
  have he := hω N t
  rw [min_eq_left ht] at he
  exact Prod.ext (Real.exp_injective (sub_eq_zero.mp he)) (hωfactor t)

end LSV.OriginalLSVCoefficientValues
