/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Foundations.Optimization.ButterflyBudget
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Reallocation of the masses of butterfly vertices

A feasible resource allocation removes its charges from the vertex
atoms and inserts the physical column laws. The integral identity uses
all the columns simultaneously, including shared vertices.
-/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Optimization

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The nonvertex part of the law, the remaining vertex masses, and the proposed column measures. -/
noncomputable def reallocateVertexMasses (base : Measure ℝ) (nodes : I → ℝ)
    (capacity : I → ℝ) (A : I → J → ℝ) (mass : J → ℝ) (column : J → Measure ℝ) : Measure ℝ :=
  base + ((∑ i, ENNReal.ofReal (capacity i - multiply A mass i) • Measure.dirac (nodes i)) +
    ∑ j, ENNReal.ofReal (mass j) • column j)

private theorem integral_col_measure_sum {K : Type*} [Fintype K] (mass : K → ℝ)
    (column : K → Measure ℝ) (f : ℝ → ℝ)
    (hmass : ∀ j, 0 ≤ mass j) (hf : ∀ j, Integrable f (column j)) :
    ∫ x, f x ∂(∑ j, ENNReal.ofReal (mass j) • column j) =
      ∑ j, mass j * (∫ x, f x ∂column j) := by
  rw [integral_finsetSum_measure (fun j _ => (hf j).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal, hmass, smul_eq_mul]

/-- The integral after physical reallocation is the projected value plus all column deviations. -/
theorem integral_reallocateVertexMasses (base : Measure ℝ) (nodes : I → ℝ)
    (capacity : I → ℝ) (A : I → J → ℝ) (mass : J → ℝ) (column : J → Measure ℝ)
    {f : ℝ → ℝ} (hb : Integrable f base) (hf : ∀ j, Integrable f (column j))
    (hm : ∀ j, 0 ≤ mass j) (hc : ∀ i, multiply A mass i ≤ capacity i) :
    ∫ x, f x ∂reallocateVertexMasses base nodes capacity A mass column =
      (∫ x, f x ∂base) + (∑ i, capacity i * f (nodes i)) +
        ∑ j, mass j * ((∫ x, f x ∂column j) - ∑ i, A i j * f (nodes i)) := by
  let residual := fun i => capacity i - multiply A mass i
  have hi (i : I) : Integrable f (Measure.dirac (nodes i)) := integrable_dirac (by finiteness)
  have hr : Integrable f (∑ i, ENNReal.ofReal (residual i) • Measure.dirac (nodes i)) :=
    integrable_finsetSum_measure.2 fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top
  have hcol : Integrable f (∑ j, ENNReal.ofReal (mass j) • column j) :=
    integrable_finsetSum_measure.2 fun j _ => (hf j).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂(base + ((∑ i, ENNReal.ofReal (residual i) • Measure.dirac (nodes i)) +
    ∑ j, ENNReal.ofReal (mass j) • column j))) = _
  rw [integral_add_measure hb (hr.add_measure hcol), integral_add_measure hr hcol,
    integral_col_measure_sum residual _ f (fun i => sub_nonneg.mpr (hc i)) hi,
    integral_col_measure_sum mass column f hm hf]
  simp only [integral_dirac]
  have hswap : (∑ i, multiply A mass i * f (nodes i)) =
      ∑ j, mass j * ∑ i, A i j * f (nodes i) := by
    simp only [multiply, dot, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [residual, sub_mul, mul_sub, Finset.sum_sub_distrib, hswap]
  ring

/-- Decompose the expectation into the complement of the finite nodes and their atom contributions. -/
theorem integral_split_vertices {μ : Measure ℝ} [IsFiniteMeasure μ] {nodes : I → ℝ}
    (hinj : Function.Injective nodes) {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = (∫ x in (range nodes)ᶜ, f x ∂μ) +
      ∑ i, μ.real {nodes i} * f (nodes i) := by
  have hrange : MeasurableSet (range nodes) := (finite_range nodes).measurableSet
  have hsub : (⋃ i, {nodes i}) = range nodes := iUnion_singleton_eq_range nodes
  have hdisj : Pairwise fun i j => Disjoint ({nodes i} : Set ℝ) {nodes j} :=
    fun i j hij => disjoint_singleton.mpr (fun he => hij (hinj he))
  have hre : μ.restrict (range nodes) = ∑ i, μ {nodes i} • Measure.dirac (nodes i) := by
    rw [← hsub, Measure.restrict_iUnion hdisj (fun i => measurableSet_singleton (nodes i)),
      Measure.sum_fintype]
    simp only [Measure.restrict_singleton]
  rw [← integral_add_compl hrange hf, hre,
    integral_finsetSum_measure (fun i _ =>
      (integrable_dirac (by finiteness)).smul_measure (measure_ne_top μ _))]
  simp [integral_smul_measure, integral_dirac, Measure.real, smul_eq_mul, add_comm]

/-- Put prices and other affine instruments are preserved when each column
individually matches the mixture of its endpoint atoms. -/
theorem integral_reallocate_preserved {μ : Measure ℝ} [IsFiniteMeasure μ] {nodes : I → ℝ}
    (hinj : Function.Injective nodes)
    (A : I → J → ℝ) (mass : J → ℝ) (column : J → Measure ℝ)
    {f : ℝ → ℝ} (hf : Integrable f μ) (hj : ∀ j, Integrable f (column j))
    (hm : ∀ j, 0 ≤ mass j) (hc : ∀ i, multiply A mass i ≤ μ.real {nodes i})
    (hmatch : ∀ j, ∫ x, f x ∂column j = ∑ i, A i j * f (nodes i)) :
    ∫ x, f x ∂reallocateVertexMasses (μ.restrict (range nodes)ᶜ) nodes (fun i => μ.real {nodes i})
      A mass column = ∫ x, f x ∂μ := by
  rw [integral_reallocateVertexMasses _ _ _ _ _ _ hf.restrict hj hm hc,
    integral_split_vertices hinj hf]
  simp [hmatch]

/-- The reallocated measure is a probability law when each inserted column is one. -/
theorem reallocateVertexMasses_probability {μ : Measure ℝ} [IsProbabilityMeasure μ] {nodes : I → ℝ}
    (hinj : Function.Injective nodes)
    (A : I → J → ℝ) (mass : J → ℝ) (column : J → Measure ℝ) [∀ j, IsProbabilityMeasure (column j)]
    (hm : ∀ j, 0 ≤ mass j) (hc : ∀ i, multiply A mass i ≤ μ.real {nodes i})
    (hA : ∀ j, (∑ i, A i j) = 1) :
    IsProbabilityMeasure
      (reallocateVertexMasses (μ.restrict (range nodes)ᶜ) nodes (fun i => μ.real {nodes i}) A mass column) := by
  apply isProbabilityMeasure_iff_real.mpr
  have he := integral_reallocate_preserved hinj A mass column
    (f := fun _ => (1 : ℝ)) (integrable_const 1) (fun _ => integrable_const 1) hm hc
    (fun j => by simp [hA j])
  simpa using he

/-- Reallocation uses only nonnegative support when the base, vertices and every column do. -/
theorem reallocateVertexMasses_nonnegative (base : Measure ℝ) (nodes : I → ℝ)
    (capacity : I → ℝ) (A : I → J → ℝ) (mass : J → ℝ) (column : J → Measure ℝ)
    (hb : ∀ᵐ x ∂base, 0 ≤ x) (hnode : ∀ i, 0 ≤ nodes i) (hcol : ∀ j, ∀ᵐ x ∂column j, 0 ≤ x) :
    ∀ᵐ x ∂reallocateVertexMasses base nodes capacity A mass column, 0 ≤ x := by
  rw [reallocateVertexMasses, ae_add_measure_iff, ae_add_measure_iff,
    ae_finsetSum_measure_iff, ae_finsetSum_measure_iff]
  exact ⟨hb, (fun i _ => Measure.ae_smul_measure
    ((ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr (hnode i)) _),
    fun j _ => Measure.ae_smul_measure (hcol j) _⟩

end DufetelleMath.MathematicalFinance
