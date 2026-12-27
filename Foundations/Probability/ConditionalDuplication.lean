/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV
noncomputable section
variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]

/-- Conditional iid product; both copies use the same input. -/
def duplicateLaw (μ : Measure E) (K : Kernel E Z) : Measure (E × (Z × Z)) :=
  μ ⊗ₘ (K ×ₖ K)

/-- Diagonal conditional product forces one of each complementary pair to be null. -/
theorem diagonal_zero_or_compl_zero (ν : Measure Z) [IsProbabilityMeasure ν]
    (hd : ∀ᵐ w ∂(ν.prod ν), w.1 = w.2) (A : Set Z) (_hA : MeasurableSet A) :
    ν A = 0 ∨ ν Aᶜ = 0 := by
  have hnull : (ν.prod ν) {w : Z × Z | ¬ w.1 = w.2} = 0 := ae_iff.mp hd
  have hsub : A ×ˢ Aᶜ ⊆ {w : Z × Z | ¬ w.1 = w.2} := by
    intro w hw he
    exact hw.2 (he ▸ hw.1)
  have hz := measure_mono_null hsub hnull
  rw [Measure.prod_prod] at hz
  exact mul_eq_zero.mp hz

/-- Explicit bit decoder for a path space Borel-isomorphic to Cantor space. -/
def decodedBit (K : Kernel E Z) (e : Z ≃ᵐ (ℕ → Bool)) (n : ℕ) (i : E) : Bool :=
  if K i {z | e z n = true} = 0 then false else true

theorem decodedBit_measurable (K : Kernel E Z) (e : Z ≃ᵐ (ℕ → Bool)) (n : ℕ) :
    Measurable (decodedBit K e n) := by
  have he : Measurable (fun z : Z => e z n) := (measurable_pi_apply n).comp e.measurable
  have hA : MeasurableSet {z : Z | e z n = true} := he (measurableSet_singleton true)
  exact Measurable.ite ((K.measurable_coe hA) (measurableSet_singleton 0)) measurable_const measurable_const

def decode (K : Kernel E Z) (e : Z ≃ᵐ (ℕ → Bool)) (i : E) : Z :=
  e.symm (fun n => decodedBit K e n i)

theorem decode_measurable (K : Kernel E Z) (e : Z ≃ᵐ (ℕ → Bool)) :
    Measurable (decode K e) := by
  apply e.symm.measurable.comp
  exact Measurable.of_eval (fun n => decodedBit_measurable K e n)

/-- Fibrewise uniqueness yields an actual measurable selector, not a
choice of a point in each fibre without a measurability proof. -/
theorem decode_fibre (K : Kernel E Z) [IsMarkovKernel K]
    (e : Z ≃ᵐ (ℕ → Bool)) (i : E)
    (hd : ∀ᵐ w ∂((K i).prod (K i)), w.1 = w.2) :
    ∀ᵐ z ∂(K i), z = decode K e i := by
  have hb (n : ℕ) : ∀ᵐ z ∂(K i), e z n = decodedBit K e n i := by
    let A : Set Z := {z | e z n = true}
    have hA : MeasurableSet A := ((measurable_pi_apply n).comp e.measurable) (measurableSet_singleton true)
    rcases diagonal_zero_or_compl_zero (K i) hd A hA with hz | hz
    · have hnot : ∀ᵐ z ∂(K i), z ∉ A := by
        apply ae_iff.mpr
        simpa using hz
      filter_upwards [hnot] with z hzn
      have hn : e z n ≠ true := hzn
      have hf : e z n = false := by cases h : e z n <;> simp_all
      simpa [decodedBit, A, hz] using hf
    · have hmem : ∀ᵐ z ∂(K i), z ∈ A := ae_iff.mpr hz
      have hzero : K i A ≠ 0 := by
        intro h0
        have h1 := measure_union disjoint_compl_right hA.compl (μ := K i)
        rw [Set.union_compl_self, measure_univ, h0, hz, add_zero] at h1
        exact one_ne_zero h1
      filter_upwards [hmem] with z hzm
      have ht : e z n = true := hzm
      simpa [decodedBit, A, hzero] using ht
  filter_upwards [ae_all_iff.mpr hb] with z hz
  apply e.injective
  simpa [decode] using funext hz

/-- The diagonal of the full conditional product yields diagonal fibres. -/
theorem diagonal_fibres (μ : Measure E) [IsProbabilityMeasure μ]
    (K : Kernel E Z) [IsMarkovKernel K]
    (h : ∀ᵐ w ∂(duplicateLaw μ K), w.2.1 = w.2.2) :
    ∀ᵐ i ∂μ, ∀ᵐ z ∂((K i).prod (K i)), z.1 = z.2 := by
  have hh := Measure.ae_ae_of_ae_compProd (by simpa [duplicateLaw] using h :
    ∀ᵐ w ∂(μ ⊗ₘ (K ×ₖ K)), w.2.1 = w.2.2)
  filter_upwards [hh] with i hi
  simpa only [Kernel.prod_apply] using hi

/-- Convert diagonal coupling to measurable graph concentration under the
single-copy law. Compatibility with the past must be established separately. -/
theorem diagonal_graph (μ : Measure E) [IsProbabilityMeasure μ]
    (K : Kernel E Z) [IsMarkovKernel K] [MeasurableEq Z] (e : Z ≃ᵐ (ℕ → Bool))
    (h : ∀ᵐ w ∂(duplicateLaw μ K), w.2.1 = w.2.2) :
    ∀ᵐ w ∂(μ ⊗ₘ K), w.2 = decode K e w.1 := by
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_eq_fun measurable_snd ((decode_measurable K e).comp measurable_fst)
  · filter_upwards [diagonal_fibres μ K h] with i hi
    exact decode_fibre K e i hi

/-- A graph concentrated disintegration recovers the source random variable. -/
theorem disintegrated_decoder {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Ω → E) (X : Ω → Z)
    (hI : Measurable I) (hX : Measurable X) (e : Z ≃ᵐ (ℕ → Bool))
    (hd : ∀ᵐ w ∂(duplicateLaw (μ.map I) (condDistrib X I μ)), w.2.1 = w.2.2) :
    ∃ F : E → Z, Measurable F ∧ X =ᵐ[μ] (F ∘ I) := by
  let K := condDistrib X I μ
  let F := decode K e
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  have hg := diagonal_graph (μ.map I) K e hd
  rw [show (μ.map I) ⊗ₘ K = μ.map (fun ω => (I ω, X ω)) from
    compProd_map_condDistrib hI.aemeasurable hX.aemeasurable] at hg
  exact ⟨F, decode_measurable K e, ae_of_ae_map (hI.prodMk hX).aemeasurable hg⟩

/-- Transfer a past-only coordinate factorization to an arbitrary input law.
The target past sigma algebra is explicit; global measurability alone is not enough. -/
theorem past_coordinate_transfer {Ω Ω' P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace P]
    (μ : Measure Ω) (ν : Measure Ω') (I : Ω → E) (hI : Measurable I)
    (J : Ω' → E) (hJ : HasLaw J (μ.map I) ν)
    (F : E → ℝ) (hF : Measurable F) (past : E → P) (hpast : Measurable past)
    (f : P → ℝ) (hf : Measurable f)
    (he : ∀ᵐ ω ∂μ, F (I ω) = f (past (I ω)))
    (𝒢 : MeasurableSpace Ω') (Jpast : Ω' → P)
    (hJpast : Measurable[𝒢] Jpast)
    (hJpastEq : (fun ω => past (J ω)) =ᵐ[ν] Jpast) :
    AEStronglyMeasurable[𝒢] (fun ω => F (J ω)) ν := by
  have hs : MeasurableSet {u : E | F u = f (past u)} :=
    measurableSet_eq_fun hF (hf.comp hpast)
  have hin : ∀ᵐ u ∂μ.map I, F u = f (past u) :=
    (ae_map_iff hI.aemeasurable hs).mpr he
  rw [← hJ.map_eq] at hin
  have hout := ae_of_ae_map hJ.aemeasurable hin
  refine ⟨fun ω => f (Jpast ω), (hf.comp hJpast).stronglyMeasurable, ?_⟩
  filter_upwards [hout, hJpastEq] with ω hω hω'
  exact hω.trans (congrArg f hω')

end
end LSV
