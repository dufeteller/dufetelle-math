/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.PositiveFactorProjection

/-! Conditional variance projection onto the joint time and log-price law. -/

open MeasureTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Probability

/-- The measure obtained by observing time and log-price on the
path-space time law. This need not have a density. -/
noncomputable def logPriceTimeLaw {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure ℝ) (μ : Measure Ω) (X : ℝ × Ω → ℝ) : Measure (ℝ × ℝ) :=
  (τ.prod μ).map (fun z => (z.1,X z))

/-- The local variance obtained from the realized factor and leverage
keeps the pathwise LSV variance and gives the scalar weak pairing on the
same time and log-price law. In an Itô balance, the two bounded test
functions are the time derivative and half the difference of the
second and first price derivatives. -/
theorem exists_logPriceTime_conditionalVariance
    {Ω : Type*} [MeasurableSpace Ω] (τ : Measure ℝ) [IsFiniteMeasure τ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X V : ℝ × Ω → ℝ}
    (hX : Measurable X) (hV : Integrable V (τ.prod μ)) (hV₀ : ∀ᵐ z ∂τ.prod μ, 0 < V z)
    (b : ℝ → ℝ) (hb : Measurable b) (hbPos : ∀ t, 0 < b t)
    (hbBound : ∃ C : ℝ, ∀ t, ‖b t‖ ≤ C) :
    let Z := fun z : ℝ × Ω => (z.1,X z)
    ∃ M a : ℝ × ℝ → ℝ, Measurable M ∧ Measurable a ∧ (∀ z, 0 < M z) ∧
      (∀ z, a z = b z.1 * M z) ∧
      ((τ.prod μ)[V | MeasurableSpace.comap Z inferInstance] =ᵐ[τ.prod μ] M ∘ Z) ∧
      (∀ z, a (Z z) * V z / M (Z z) = b z.1 * V z) ∧
      (∀ ψ φ : ℝ × ℝ → ℝ, Measurable ψ → Measurable φ →
        (∃ C : ℝ, ∀ z, ‖ψ z‖ ≤ C) → (∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) →
        (∫ z, ψ (Z z) + φ (Z z) * (b z.1 * V z) ∂τ.prod μ) =
          ∫ z, ψ z + φ z * a z ∂logPriceTimeLaw τ μ X) := by
  let Z := fun z : ℝ × Ω => (z.1,X z)
  have hZ : Measurable Z := measurable_fst.prodMk hX
  have hb' : Measurable (fun z : ℝ × ℝ => b z.1) := hb.comp measurable_fst
  obtain ⟨C,hC⟩ := hbBound
  obtain ⟨M,a,hM,ha,hM₀,_,hDef,hCond,hVar,hTest⟩ :=
    exists_projectedFactorVariance (τ.prod μ) hZ hV hV₀ (fun z => b z.1) hb'
      (fun z => hbPos z.1) ⟨C,fun z => hC z.1⟩
  exact ⟨M,a,hM,ha,hM₀,hDef,hCond,hVar,hTest⟩

/-- A nonzero log-price--factor covariance rules out a constant
conditional factor on the log-price marginal. -/
theorem conditionalFactor_not_ae_const_of_centered_pair
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X V : Ω → ℝ} (hX : Measurable X) (hX₂ : MemLp X 2 μ) (hV₂ : MemLp V 2 μ)
    (M : ℝ → ℝ) (hCond : (μ[V | MeasurableSpace.comap X inferInstance]) =ᵐ[μ] M ∘ X)
    (hCov : (∫ ω, (X ω - ∫ ζ, X ζ ∂μ) * V ω ∂μ) ≠ 0)
    (a : ℝ) : ¬ (M =ᵐ[μ.map X] fun _ => a) := by
  intro hConst
  let m := MeasurableSpace.comap X inferInstance
  let f := fun ω => X ω - ∫ ζ, X ζ ∂μ
  have hm : m ≤ mΩ := hX.comap_le
  have hf : StronglyMeasurable[m] f :=
    (comap_measurable X).stronglyMeasurable.sub stronglyMeasurable_const
  have hI : Integrable f μ := (hX₂.integrable one_le_two).sub (integrable_const _)
  have hMean : (∫ ω, f ω ∂μ) = 0 := by
    change (∫ ω, X ω - (∫ ζ, X ζ ∂μ) ∂μ) = 0
    rw [integral_sub (hX₂.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hFV : Integrable (f * V) μ := (hX₂.sub (memLp_const (∫ ζ, X ζ ∂μ))).integrable_mul hV₂
  have hCondConst : condExp (m₀ := mΩ) m μ V =ᵐ[μ] fun _ => a :=
    hCond.trans (ae_of_ae_map hX.aemeasurable hConst)
  apply hCov
  change (∫ ω, f ω * V ω ∂μ) = 0
  calc
    _ = ∫ ω, (condExp (m₀ := mΩ) m μ (f * V)) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, f ω * a ∂μ := integral_congr_ae
      ((condExp_mul_of_stronglyMeasurable_left hf hFV (hV₂.integrable one_le_two)).trans
        (hCondConst.mono fun ω hω => congrArg (f ω * ·) hω))
    _ = 0 := by rw [integral_mul_const, hMean, zero_mul]

/-- The factor-pairing formula has strictly negative value when its
drift integrand is strictly positive and the crossed integrand
is nonnegative. -/
theorem logPrice_factorCovariance_neg_of_kernels {t : ℝ} (ht : 0 < t)
    (drift cross : ℝ → ℝ)
    (hDrift : IntegrableOn drift (Ioc 0 t)) (hDrift₀ : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 < drift s)
    (hCross₀ : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 ≤ cross s) :
    -(∫ s in Ioc 0 t, drift s)/2 - (∫ s in Ioc 0 t, cross s) < 0 := by
  let ν := volume.restrict (Ioc 0 t)
  have hS : Function.support drift =ᵐ[ν] univ :=
    hDrift₀.mono fun _ h => propext (iff_of_true h.ne' (mem_univ _))
  have hD : 0 < ∫ s, drift s ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae (hDrift₀.mono fun _ h => h.le) hDrift).mpr
    rw [measure_congr hS, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr ht
  linarith only [hD, integral_nonneg_of_ae hCross₀]

end DufetelleMath.MathematicalFinance
