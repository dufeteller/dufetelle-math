/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SmallerStopIntegral
import LSV.LocalizedFiniteCrossCompensator

/-! The bracket of the difference of two prices driven by the same orthogonal
Brownian pair. All four stopped integrals are genuine finite Itô integrals. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace LSV.OriginalLSVCoefficientValues

private theorem compensated_difference_square
    {d : OriginalLSVCoefficientValues} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) {θ a b : ℝ → Ω → ℝ}
    {J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : Martingale J ℱ μ) (hK : Martingale K ℱ μ)
    (hAm : Measurable (fun w : ℝ × Ω => (a w.1 w.2 - b w.1 w.2)^2 * θ w.1 w.2))
    (hi : ∀ᵐ ω ∂μ, IntegrableOn (fun s => (a s ω)^2 * θ s ω) (Ioc 0 d.T) ∧
      IntegrableOn (fun s => (b s ω)^2 * θ s ω) (Ioc 0 d.T) ∧
      IntegrableOn (fun s => a s ω * b s ω * θ s ω) (Ioc 0 d.T))
    (hJJ : Martingale (fun t ω => (J t ω)^2 - ∫ s in Ioc 0 t.val, (a s ω)^2 * θ s ω) ℱ μ)
    (hKK : Martingale (fun t ω => (K t ω)^2 - ∫ s in Ioc 0 t.val, (b s ω)^2 * θ s ω) ℱ μ)
    (hJK : Martingale (fun t ω => J t ω * K t ω - ∫ s in Ioc 0 t.val, a s ω * b s ω * θ s ω) ℱ μ) :
    Martingale (fun t ω => (J t ω - K t ω)^2 -
      ∫ s in Ioc 0 t.val, (a s ω - b s ω)^2 * θ s ω) ℱ μ := by
  let Q := fun (t : Icc (0 : ℝ) d.T) ω => (J t ω - K t ω)^2 -
    ∫ s in Ioc 0 t.val, (a s ω - b s ω)^2 * θ s ω
  let P := fun (t : Icc (0 : ℝ) d.T) ω =>
    ((J t ω)^2 - ∫ s in Ioc 0 t.val, (a s ω)^2 * θ s ω) +
      ((K t ω)^2 - ∫ s in Ioc 0 t.val, (b s ω)^2 * θ s ω) -
        2 * (J t ω * K t ω - ∫ s in Ioc 0 t.val, a s ω * b s ω * θ s ω)
  have hM : Martingale P ℱ μ := (hJJ.add hKK).sub (hJK.smul (2 : ℝ))
  have he (t : Icc (0 : ℝ) d.T) : P t =ᵐ[μ] Q t := by
    filter_upwards [hi] with ω ⟨ha, hb, hab⟩
    have hr : Ioc (0 : ℝ) t.val ⊆ Ioc 0 d.T := Ioc_subset_Ioc le_rfl t.property.2
    have ha' := ha.mono_set hr
    have hb' := hb.mono_set hr
    have hab' := hab.mono_set hr
    have hAB : IntegrableOn (fun s => (a s ω)^2 * θ s ω + (b s ω)^2 * θ s ω) (Ioc 0 t.val) :=
      ha'.add hb'
    have hAB' : (∫ s in Ioc 0 t.val, (a s ω - b s ω)^2 * θ s ω) =
        (∫ s in Ioc 0 t.val, (a s ω)^2 * θ s ω) + (∫ s in Ioc 0 t.val, (b s ω)^2 * θ s ω) -
          2 * (∫ s in Ioc 0 t.val, a s ω * b s ω * θ s ω) := by
      calc
        _ = ∫ s in Ioc 0 t.val, ((a s ω)^2 * θ s ω + (b s ω)^2 * θ s ω) -
            2 * (a s ω * b s ω * θ s ω) := by congr 1; funext s; ring
        _ = _ := by rw [integral_sub hAB (hab'.const_mul 2), integral_add ha' hb', integral_const_mul]
    dsimp only [P, Q]
    rw [hAB']
    ring
  have hQa : StronglyAdapted ℱ Q := by
    have h := stronglyAdapted_relativeCompleted_of_ae μ ℱ Q (fun t =>
      (((hJ.stronglyAdapted t).mono (ℱ.le t)).measurable.sub
        ((hK.stronglyAdapted t).mono (ℱ.le t)).measurable).pow_const 2 |>.sub
        hAm.stronglyMeasurable.integral_prod_left'.measurable)
      (fun t => (hM.stronglyAdapted t).aestronglyMeasurable.congr (he t))
    rwa [hc] at h
  exact hM.congr hQa he

/-- Finite integrals driven by the same martingale have the squared
coefficient difference as the bracket density of their difference. -/
theorem finiteBracketIntegrals_difference_compensator
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (θ : ℝ → Ω → ℝ)
    (hθm : Measurable (fun w : ℝ × Ω => θ w.1 w.2))
    (hθi : Integrable (fun w : Ω × ℝ => θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ s ω, 0 ≤ θ s ω)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hWM : Martingale W ℱ μ)
    (hWQ : Martingale (fun t ω => (W t ω)^2 - d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (p r J K : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hp : IsStronglyProgressive ℱ p) (hr : IsStronglyProgressive ℱ r)
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ (d.progressiveRealExtension hT.le p) J)
    (hK : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ (d.progressiveRealExtension hT.le r) K)
    (hJM : Martingale J ℱ μ) (hKM : Martingale K ℱ μ) :
    let F := d.progressiveRealExtension hT.le (Ω := Ω)
    let ν := μ.prod (volume.restrict (Ioc 0 d.T))
    Integrable (fun w : Ω × ℝ => (F p w.2 w.1 - F r w.2 w.1)^2 * θ w.2 w.1) ν ∧
    Martingale (fun t ω => (J t ω - K t ω)^2 -
        ∫ s in Ioc 0 t.val, (F p s ω - F r s ω)^2 * θ s ω) ℱ μ := by
  intro F ν
  have hself : Martingale (fun t ω => W t ω * W t ω - d.bracketDensityPrimitive θ t ω) ℱ μ := by
    simpa only [pow_two] using hWQ
  have hh := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ W W θ θ θ
    hWM hWM hθm hθm hθm hθi hθi (ae_of_all _ (fun w => ⟨hθn _ _, hθn _ _, by rw [sq]⟩))
    hWQ hWQ hself hW2 hW2 hWc hWc
  obtain ⟨hpi, hpQ⟩ := hh p p J J hp hp hJ hJ hJM hJM
  obtain ⟨hri, hrQ⟩ := hh r r K K hr hr hK hK hKM hKM
  obtain ⟨hpri, hprQ⟩ := hh p r J K hp hr hJ hK hJM hKM
  have hpi' : Integrable (fun w : Ω × ℝ => (F p w.2 w.1)^2 * θ w.2 w.1) ν := by
    simpa only [sq] using hpi
  have hri' : Integrable (fun w : Ω × ℝ => (F r w.2 w.1)^2 * θ w.2 w.1) ν := by
    simpa only [sq] using hri
  have hh' : Integrable (fun w : Ω × ℝ =>
      ((F p w.2 w.1)^2 * θ w.2 w.1 + (F r w.2 w.1)^2 * θ w.2 w.1) -
        2 * (F p w.2 w.1 * F r w.2 w.1 * θ w.2 w.1)) ν :=
    (hpi'.add hri').sub (hpri.const_mul 2)
  refine ⟨hh'.congr (ae_of_all _ (fun w => by ring)), ?_⟩
  apply compensated_difference_square hc hJM hKM
  · exact (((d.progressiveRealExtension_measurable hT.le ℱ p hp).sub
      (d.progressiveRealExtension_measurable hT.le ℱ r hr)).pow_const 2).mul hθm
  · filter_upwards [hpi'.prod_right_ae, hri'.prod_right_ae, hpri.prod_right_ae] with ω hp' hr' hpr'
    exact ⟨hp', hr', hpr'⟩
  · simpa only [sq, hc] using hpQ
  · simpa only [sq, hc] using hrQ
  · simpa only [hc] using hprQ

/-- After a common stop, the difference of two price integrals has the sum
of the squared coefficient differences as its bracket density. The mixed
products vanish because the driving Brownian pair has zero mixed bracket. -/
theorem stopped_price_integrals_difference_compensator
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (B U a b c e J₁ J₂ K₁ K₂ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0 : ℝ) d.T))))
    (ha : IsStronglyProgressive ℱ a) (hb : IsStronglyProgressive ℱ b)
    (hce : IsStronglyProgressive ℱ c) (he : IsStronglyProgressive ℱ e)
    (hJ₁M : Martingale J₁ ℱ μ) (hJ₂M : Martingale J₂ ℱ μ)
    (hK₁M : Martingale K₁ ℱ μ) (hK₂M : Martingale K₂ ℱ μ)
    (hJ₁ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ (fun t ω => B (min t (τ ω)) ω)
      (d.stoppedBracketDensity (fun _ _ => 1) τ) (d.progressiveRealExtension hT.le a) J₁)
    (hJ₂ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ (fun t ω => B (min t (τ ω)) ω)
      (d.stoppedBracketDensity (fun _ _ => 1) τ) (d.progressiveRealExtension hT.le b) J₂)
    (hK₁ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ (fun t ω => U (min t (τ ω)) ω)
      (d.stoppedBracketDensity (fun _ _ => 1) τ) (d.progressiveRealExtension hT.le c) K₁)
    (hK₂ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ (fun t ω => U (min t (τ ω)) ω)
      (d.stoppedBracketDensity (fun _ _ => 1) τ) (d.progressiveRealExtension hT.le e) K₂) :
    let θ := d.stoppedBracketDensity (fun _ _ => 1) τ
    let q := fun s ω => ((d.progressiveRealExtension hT.le a s ω -
      d.progressiveRealExtension hT.le b s ω)^2 + (d.progressiveRealExtension hT.le c s ω -
      d.progressiveRealExtension hT.le e s ω)^2) * θ s ω
    let D := fun t ω => (J₁ t ω - J₂ t ω) + (K₁ t ω - K₂ t ω)
    Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
      Martingale D ℱ μ ∧
      Martingale (fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω) ℱ μ := by
  intro θ q D
  let Bs := fun t ω => B (min t (τ ω)) ω
  let Us := fun t ω => U (min t (τ ω)) ω
  obtain ⟨hBM, hB2, hθi, hBQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ B hB.martingale
    hB.square_martingale hB.memLp_two hBc τ hτ
  obtain ⟨hUM, hU2, -, hUQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ U hU.martingale
    hU.square_martingale hU.memLp_two hUc τ hτ
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const τ
    (d.finite_stoppingTime_measurable ℱ τ hτ)
  have hθn (s ω) : 0 ≤ θ s ω := indicator_nonneg (fun _ _ => zero_le_one) _
  have hBsc (ω) : Continuous (Bs · ω) := (hBc ω).comp (continuous_id.min continuous_const)
  have hUsc (ω) : Continuous (Us · ω) := (hUc ω).comp (continuous_id.min continuous_const)
  have hBUs : Martingale (fun t ω => Bs t ω * Us t ω -
      d.bracketDensityPrimitive (fun _ _ => 0) t ω) ℱ μ := by
    simpa [bracketDensityPrimitive, Bs, Us] using d.continuous_martingale_stopped hT μ ℱ _ hBU
      (fun ω => (hBc ω).mul (hUc ω)) τ hτ
  let F := d.progressiveRealExtension hT.le (Ω := Ω)
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  have hcross := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ
    Bs Us θ θ (fun _ _ => 0) hBM hUM hθm hθm measurable_const hθi hθi
    (ae_of_all _ (fun w => ⟨hθn _ _, hθn _ _, by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using mul_nonneg (hθn w.2 w.1) (hθn w.2 w.1)⟩))
    hBQ hUQ hBUs hB2 hU2 hBsc hUsc
  have hmixed (p r J K : Icc (0 : ℝ) d.T → Ω → ℝ)
      (hp : IsStronglyProgressive ℱ p) (hr : IsStronglyProgressive ℱ r)
      (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ Bs θ (F p) J)
      (hK : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ Us θ (F r) K)
      (hJM : Martingale J ℱ μ) (hKM : Martingale K ℱ μ) :
      Martingale (fun t ω => J t ω * K t ω) ℱ μ := by
    simpa only [mul_zero, integral_zero, sub_zero, hc] using
      (hcross p r J K hp hr hJ hK hJM hKM).2
  obtain ⟨hji, hj⟩ := d.finiteBracketIntegrals_difference_compensator hT μ ℱ hc θ hθm hθi hθn
    Bs hBM hBQ hB2 hBsc a b J₁ J₂ ha hb hJ₁ hJ₂ hJ₁M hJ₂M
  obtain ⟨hki, hk⟩ := d.finiteBracketIntegrals_difference_compensator hT μ ℱ hc θ hθm hθi hθn
    Us hUM hUQ hU2 hUsc c e K₁ K₂ hce he hK₁ hK₂ hK₁M hK₂M
  have hq : Integrable (fun w : Ω × ℝ => q w.2 w.1) ν :=
    (hji.add hki).congr (ae_of_all _ (fun w => by dsimp only [q, F, Pi.add_apply]; rw [add_mul]))
  have hmix : Martingale (fun t ω => (J₁ t ω - J₂ t ω) * (K₁ t ω - K₂ t ω)) ℱ μ := by
    apply ((hmixed a c J₁ K₁ ha hce hJ₁ hK₁ hJ₁M hK₁M).sub
      (hmixed a e J₁ K₂ ha he hJ₁ hK₂ hJ₁M hK₂M) |>.sub
      (hmixed b c J₂ K₁ hb hce hJ₂ hK₁ hJ₂M hK₁M) |>.add
      (hmixed b e J₂ K₂ hb he hJ₂ hK₂ hJ₂M hK₂M)).congr
    · exact fun t => (((hJ₁M.sub hJ₂M).stronglyAdapted t).mul ((hK₁M.sub hK₂M).stronglyAdapted t))
    · exact fun t => ae_of_all _ (fun ω => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hDM : Martingale D ℱ μ := (hJ₁M.sub hJ₂M).add (hK₁M.sub hK₂M)
  let Q := fun t ω => (D t ω)^2 - d.bracketDensityPrimitive q t ω
  let P := fun (t : Icc (0 : ℝ) d.T) ω =>
    ((J₁ t ω - J₂ t ω)^2 - ∫ s in Ioc 0 t.val, (F a s ω - F b s ω)^2 * θ s ω) +
      ((K₁ t ω - K₂ t ω)^2 - ∫ s in Ioc 0 t.val, (F c s ω - F e s ω)^2 * θ s ω) +
        2 * ((J₁ t ω - J₂ t ω) * (K₁ t ω - K₂ t ω))
  have hM : Martingale P ℱ μ := (hj.add hk).add (hmix.smul (2 : ℝ))
  have hEq (t : Icc (0 : ℝ) d.T) : P t =ᵐ[μ] Q t := by
    filter_upwards [hji.prod_right_ae, hki.prod_right_ae] with ω hωj hωk
    have hr : Ioc (0 : ℝ) t.val ⊆ Ioc 0 d.T := Ioc_subset_Ioc le_rfl t.property.2
    change IntegrableOn _ (Ioc 0 d.T) at hωj hωk
    dsimp only [P, Q, D, bracketDensityPrimitive, q]
    simp only [add_mul]
    rw [integral_add (hωj.mono_set hr) (hωk.mono_set hr)]
    ring
  have hQa : StronglyAdapted ℱ Q := by
    have hFm p (hp : IsStronglyProgressive ℱ p) := d.progressiveRealExtension_measurable hT.le ℱ p hp
    have hqm : Measurable (fun w : ℝ × Ω => q w.1 w.2) :=
      ((((hFm a ha).sub (hFm b hb)).pow_const 2).add
        (((hFm c hce).sub (hFm e he)).pow_const 2)).mul hθm
    have hh := stronglyAdapted_relativeCompleted_of_ae μ ℱ Q (fun t =>
      (((hDM.stronglyAdapted t).mono (ℱ.le t)).measurable.pow_const 2).sub
        hqm.stronglyMeasurable.integral_prod_left'.measurable)
      (fun t => (hM.stronglyAdapted t).aestronglyMeasurable.congr (hEq t))
    rwa [hc] at hh
  exact ⟨hq, hDM, hM.congr hQa hEq⟩

end LSV.OriginalLSVCoefficientValues
