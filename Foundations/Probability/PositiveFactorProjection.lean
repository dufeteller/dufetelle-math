/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-! Positive conditional projection of a prescribed factor on its observed state. -/

open MeasureTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- An integrable strictly positive random variable has strictly
positive conditional expectation almost everywhere. -/
theorem condExp_pos_ae_of_pos {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {V : Ω → ℝ} (hV : Integrable V μ) (hV₀ : ∀ᵐ ω ∂μ, 0 < V ω) :
    ∀ᵐ ω ∂μ, 0 < (μ[V | m]) ω := by
  let A := {ω | (μ[V | m]) ω ≤ 0}
  have hA : MeasurableSet[m] A :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hAambient := hm A hA
  have hC₀ : 0 ≤ᵐ[μ] μ[V | m] := condExp_nonneg (hV₀.mono fun _ h => h.le)
  have hZ : (∫ ω in A, (μ[V | m]) ω ∂μ) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ.restrict A := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hC₀, ae_restrict_mem hAambient] with ω hω hmem
        exact le_antisymm hmem hω
      _ = 0 := integral_zero Ω ℝ
  rw [setIntegral_condExp hm hV hA] at hZ
  have hfZero : V =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (hV₀.mono fun _ h => h.le))
      hV.integrableOn).mp hZ
  have hFalse : ∀ᵐ _ ∂μ.restrict A, False := by
    filter_upwards [hfZero, ae_restrict_of_ae hV₀] with ω hω hpos
    exact hpos.ne' hω
  have hNull : μ A = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hFalse
  exact ae_iff.mpr (by simpa only [not_lt] using hNull)

/-- Choose a measurable strictly positive version of the conditional
factor on the observed state. Its projection preserves every bounded
measurable state-weighted pairing. The state may include calendar time. -/
theorem exists_positive_conditionalFactor_projection {Ω S : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → S} (hX : Measurable X)
    {V : Ω → ℝ} (hV : Integrable V μ) (hV₀ : ∀ᵐ ω ∂μ, 0 < V ω) :
    ∃ M : S → ℝ, Measurable M ∧ (∀ x, 0 < M x) ∧
      (μ[V | MeasurableSpace.comap X inferInstance] =ᵐ[μ] M ∘ X) ∧
      Integrable M (μ.map X) ∧
      (∀ φ : S → ℝ, Measurable φ →
        (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        (∫ ω, φ (X ω) * V ω ∂μ) = ∫ x, φ x * M x ∂μ.map X) := by
  let m := MeasurableSpace.comap X inferInstance
  have hm : m ≤ mΩ := hX.comap_le
  obtain ⟨N,hN,he⟩ :=
    (show Measurable[m] (condExp (m₀ := mΩ) m μ V) from stronglyMeasurable_condExp.measurable).exists_eq_measurable_comp
  let M := fun x => max (N x) 0 + if 0 < N x then 0 else 1
  have hM : Measurable M := by
    unfold M
    exact (hN.max measurable_const).add
      (measurable_const.ite (measurableSet_lt measurable_const hN) measurable_const)
  have hPos (x : S) : 0 < M x := by
    by_cases h : 0 < N x
    · simpa only [M, ite_eq_left h, add_zero, max_eq_left h.le] using h
    · simp [M, ite_eq_right h, max_eq_right (le_of_not_gt h)]
  have he' : condExp (m₀ := mΩ) m μ V =ᵐ[μ] M ∘ X := by
    filter_upwards [condExp_pos_ae_of_pos (mΩ := mΩ) (μ := μ) (m := m) hm hV hV₀] with ω hω
    rw [he] at hω ⊢
    change 0 < N (X ω) at hω
    change N (X ω) = M (X ω)
    simp only [M, max_eq_left hω.le, ite_eq_left hω, add_zero]
  have hI : Integrable (M ∘ X) μ := (integrable_condExp (m₀ := mΩ) (m := m) (μ := μ) (f := V)).congr he'
  have hPush : Integrable M (@Measure.map Ω S mΩ inferInstance X μ) :=
    (integrable_map_measure hM.aestronglyMeasurable hX.aemeasurable).mpr hI
  refine ⟨M,hM,hPos,he',hPush,?_⟩
  intro φ hφ hBound
  obtain ⟨C,hC⟩ := hBound
  let w := φ ∘ X
  have hw : StronglyMeasurable[m] w := (hφ.comp (comap_measurable X)).stronglyMeasurable
  have hW : Integrable (w*V) μ :=
    hV.bdd_mul ((hw.mono hm).aestronglyMeasurable) (ae_of_all _ fun ω => hC (X ω))
  calc
    _ = ∫ ω, (condExp (m₀ := mΩ) m μ (w*V)) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, w ω * (condExp (m₀ := mΩ) m μ V) ω ∂μ :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hw hW hV)
    _ = ∫ ω, (φ (X ω)) * M (X ω) ∂μ :=
      integral_congr_ae (he'.mono fun ω hω => congrArg (w ω * ·) hω)
    _ = _ := (integral_map hX.aemeasurable (hφ.mul hM).aestronglyMeasurable).symm

/-- The state-dependent factor projection leaves the stochastic
variance unchanged after normalization. The weak scalar pairing holds
for the sum of an unweighted time test and a variance-weighted state
test, under the observed-state pushforward measure. -/
theorem exists_projectedFactorVariance {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → S} (hX : Measurable X)
    {V : Ω → ℝ} (hV : Integrable V μ) (hV₀ : ∀ᵐ ω ∂μ, 0 < V ω)
    (b : S → ℝ) (hb : Measurable b) (hbPos : ∀ x, 0 < b x)
    (hbBound : ∃ C : ℝ, ∀ x, ‖b x‖ ≤ C) :
    ∃ M a : S → ℝ, Measurable M ∧ Measurable a ∧ (∀ x, 0 < M x) ∧ (∀ x, 0 < a x) ∧
      (∀ x, a x = b x * M x) ∧
      (μ[V | MeasurableSpace.comap X inferInstance] =ᵐ[μ] M ∘ X) ∧
      (∀ ω, a (X ω) * V ω / M (X ω) = b (X ω) * V ω) ∧
      (∀ ψ φ : S → ℝ, Measurable ψ → Measurable φ →
        (∃ C : ℝ, ∀ x, ‖ψ x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        (∫ ω, ψ (X ω) + φ (X ω) * (b (X ω) * V ω) ∂μ) =
          ∫ x, ψ x + φ x * a x ∂μ.map X) := by
  obtain ⟨M,hM,hM₀,hCond,hMI, hPair⟩ := exists_positive_conditionalFactor_projection μ hX hV hV₀
  let a := fun x => b x * M x
  obtain ⟨C,hC⟩ := hbBound
  refine ⟨M,a,hM,hb.mul hM,hM₀,fun x => mul_pos (hbPos x) (hM₀ x),fun _ => rfl,hCond,?_,?_⟩
  · intro ω
    change b (X ω) * M (X ω) * V ω / M (X ω) = _
    rw [mul_right_comm (b (X ω)), mul_div_cancel_right₀ _ (hM₀ _).ne']
  · intro ψ φ hψ hφ hΨ hΦ
    obtain ⟨D,hD⟩ := hΨ
    obtain ⟨E,hE⟩ := hΦ
    let ψ' := ψ ∘ X
    let φ' := fun x => φ x * b x
    have hφ' : Measurable φ' := hφ.mul hb
    have hφBound : ∀ x, ‖φ' x‖ ≤ E*C := by
      intro x
      rw [show ‖φ' x‖ = ‖φ x‖ * ‖b x‖ from norm_mul _ _]
      exact mul_le_mul (hE x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hE x))
    have hΨI : Integrable ψ' μ := Integrable.of_bound (hψ.comp hX).aestronglyMeasurable D
      (ae_of_all _ fun ω => hD (X ω))
    have hΦI : Integrable (fun ω => φ' (X ω) * V ω) μ :=
      hV.bdd_mul (hφ'.comp hX).aestronglyMeasurable (ae_of_all _ fun ω => hφBound (X ω))
    have hΦPush : Integrable (fun x => φ' x * M x) (μ.map X) :=
      hMI.bdd_mul hφ'.aestronglyMeasurable (ae_of_all _ hφBound)
    have hΨPush : Integrable ψ (μ.map X) :=
      Integrable.of_bound hψ.aestronglyMeasurable D (ae_of_all _ hD)
    have hSum (ω : Ω) : ψ (X ω) + φ (X ω) * (b (X ω) * V ω) =
        ψ' ω + φ' (X ω) * V ω := by simp only [ψ',φ',Function.comp_apply,mul_assoc]
    simp_rw [hSum]
    have hMap : (∫ ω, ψ' ω ∂μ) = ∫ x, ψ x ∂μ.map X :=
      (integral_map hX.aemeasurable hψ.aestronglyMeasurable).symm
    rw [integral_add hΨI hΦI, hPair φ' hφ' ⟨E*C,hφBound⟩, hMap,
      ← integral_add hΨPush hΦPush]
    simp only [φ', a, mul_assoc]

end DufetelleMath.Probability
