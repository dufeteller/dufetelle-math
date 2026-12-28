/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PutButterfly
import DufetelleMath.MathematicalFinance.ButterflyReconstruction
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Monoid

/-!
# Physical realization of butterfly columns

An interior column has a specified point value or one-sided value.
Nonnegative feasible masses can be moved simultaneously from their
charged vertices to small physical displacements, preserving every
exterior put and the forward exactly.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- The selected value at a discontinuity. -/
inductive ButterflySide
  | left
  | point
  | right

/-- An interior observation and its two neighboring payoff-grid vertices. -/
structure ButterflyColumn (I : Type*) where
  left : I
  right : I
  point : ℝ
  side : ButterflySide

namespace ButterflyColumn

variable {I : Type*} (c : ButterflyColumn I) (nodes : I → ℝ)

def interior : Prop := nodes c.left < c.point ∧ c.point < nodes c.right

/-- A displacement small enough to stay inside the original closed grid cell. -/
def fits (δ : ℝ) : Prop :=
  0 ≤ δ ∧ nodes c.left ≤ c.point - δ ∧ c.point + δ ≤ nodes c.right

/-- A physical probability measure for the selected type of column. -/
noncomputable def realize (δ : ℝ) : Measure ℝ :=
  match c.side with
  | .left => barycentricMeasure (c.point - δ) (nodes c.right) c.point
  | .point => barycentricMeasure c.point c.point c.point
  | .right => barycentricMeasure (nodes c.left) (c.point + δ) c.point

private theorem integrable_barycentric (u v z : ℝ) (H : ℝ → ℝ) :
    Integrable H (barycentricMeasure u v z) := by
  have hu : Integrable H (Measure.dirac u) := integrable_dirac (by finiteness)
  have hv : Integrable H (Measure.dirac v) := integrable_dirac (by finiteness)
  exact (hu.smul_measure ENNReal.ofReal_ne_top).add_measure (hv.smul_measure ENNReal.ofReal_ne_top)

theorem integrable_realize (δ : ℝ) (H : ℝ → ℝ) : Integrable H (c.realize nodes δ) := by
  cases hs : c.side <;> simpa only [realize, hs] using integrable_barycentric _ _ _ H

theorem realize_probability {δ : ℝ} (h : c.interior nodes) (hδ : 0 ≤ δ) :
    IsProbabilityMeasure (c.realize nodes δ) := by
  cases hs : c.side with
  | left =>
    simpa only [realize, hs] using barycentricMeasure_probability (sub_le_self c.point hδ) h.2.le
  | point =>
    simpa only [realize, hs] using barycentricMeasure_probability (le_rfl : c.point ≤ c.point) le_rfl
  | right =>
    simpa only [realize, hs] using barycentricMeasure_probability h.1.le (le_add_of_nonneg_right hδ)

theorem realize_mean {δ : ℝ} (h : c.interior nodes) (hδ : 0 ≤ δ) :
    ∫ x, x ∂c.realize nodes δ = c.point := by
  cases hs : c.side with
  | left =>
    simpa only [realize, hs] using barycentricMeasure_mean (sub_le_self c.point hδ) h.2.le
  | point =>
    simpa only [realize, hs] using barycentricMeasure_mean (le_rfl : c.point ≤ c.point) le_rfl
  | right =>
    simpa only [realize, hs] using barycentricMeasure_mean h.1.le (le_add_of_nonneg_right hδ)

private theorem ae_barycentric_nonnegative {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᵐ x ∂barycentricMeasure u v z, 0 ≤ x := by
  rw [barycentricMeasure, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hu) _,
    Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hv) _⟩

theorem realize_nonnegative {δ : ℝ} (h : c.interior nodes) (hs : c.fits nodes δ)
    (hlo : 0 ≤ nodes c.left) : ∀ᵐ x ∂c.realize nodes δ, 0 ≤ x := by
  cases hside : c.side with
  | left =>
    simpa only [realize, hside] using ae_barycentric_nonnegative (hlo.trans hs.2.1)
      (hlo.trans (h.1.trans h.2).le)
  | point =>
    simpa only [realize, hside] using ae_barycentric_nonnegative (hlo.trans h.1.le) (hlo.trans h.1.le)
  | right =>
    simpa only [realize, hside] using ae_barycentric_nonnegative hlo
      (hlo.trans (h.1.le.trans (le_add_of_nonneg_right hs.1)))

theorem realize_exterior_put {δ : ℝ} (h : c.interior nodes) (hδ : c.fits nodes δ)
    {k : ℝ} (hk : k ≤ nodes c.left ∨ nodes c.right ≤ k) :
    (∫ x, putPayoff k x ∂c.realize nodes δ) =
      ∫ x, putPayoff k x ∂barycentricMeasure (nodes c.left) (nodes c.right) c.point := by
  cases hs : c.side with
  | left =>
    simpa only [realize, hs] using left_column_put h.1.le h.2.le hδ.1 hδ.2.1 hk
  | point =>
    rw [realize, hs, integral_barycentricMeasure le_rfl le_rfl,
      integral_barycentricMeasure h.1.le h.2.le]
    exact barycentric_replacement_put h.1.le le_rfl h.2.le zero_le_one
      (by simp) (by simp) hk
  | right =>
    simpa only [realize, hs] using right_column_put h.1.le h.2.le hδ.1 hδ.2.2 hk

/-- Contractual value selected for the column at a discontinuity. -/
def RewardLimit (H : ℝ → ℝ) (value : ℝ) : Prop :=
  match c.side with
  | .left => Tendsto H (𝓝[<] c.point) (𝓝 value)
  | .point => H c.point = value
  | .right => Tendsto H (𝓝[>] c.point) (𝓝 value)

theorem tendsto_realize_integral (h : c.interior nodes) {H : ℝ → ℝ} {value : ℝ}
    (hv : c.RewardLimit H value) :
    Tendsto (fun δ => ∫ x, H x ∂c.realize nodes δ) (𝓝[>] (0 : ℝ)) (𝓝 value) := by
  cases hs : c.side with
  | left => exact (by
      simpa only [realize, hs] using tendsto_left_column h.2 (by simpa only [RewardLimit, hs] using hv))
  | point =>
    have hpoint : H c.point = value := by simpa only [RewardLimit, hs] using hv
    simp [realize, hs, integral_barycentricMeasure le_rfl le_rfl, lowerAtomMass, upperAtomMass, hpoint]
  | right => exact (by
      simpa only [realize, hs] using tendsto_right_column h.1 (by simpa only [RewardLimit, hs] using hv))

variable [DecidableEq I]

/-- The exact charges this column consumes at the two neighboring vertices. -/
noncomputable def charge (i : I) : ℝ :=
  (if i = c.left then lowerAtomMass (nodes c.left) (nodes c.right) 1 c.point else 0) +
  (if i = c.right then upperAtomMass (nodes c.left) (nodes c.right) 1 c.point else 0)

variable [Fintype I]

theorem charge_sum_mul (f : ℝ → ℝ) :
    ∑ i, c.charge nodes i * f (nodes i) =
      lowerAtomMass (nodes c.left) (nodes c.right) 1 c.point * f (nodes c.left) +
      upperAtomMass (nodes c.left) (nodes c.right) 1 c.point * f (nodes c.right) := by
  classical
  simp [charge, add_mul, Finset.sum_add_distrib, ite_mul]

theorem charge_sum : ∑ i, c.charge nodes i = 1 := by
  have h := c.charge_sum_mul nodes (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (atomMass_sum _ _ _ _)

theorem charge_mean (h : c.interior nodes) : ∑ i, c.charge nodes i * nodes i = c.point := by
  have hs := (c.charge_sum_mul nodes id).trans
    ((integral_barycentricMeasure h.1.le h.2.le id).symm.trans (barycentricMeasure_mean h.1.le h.2.le))
  exact hs

theorem charge_put (h : c.interior nodes) {δ : ℝ} (hδ : c.fits nodes δ)
    {k : ℝ} (hk : k ≤ nodes c.left ∨ nodes c.right ≤ k) :
    ∫ x, putPayoff k x ∂c.realize nodes δ = ∑ i, c.charge nodes i * putPayoff k (nodes i) := by
  rw [c.realize_exterior_put nodes h hδ hk, integral_barycentricMeasure h.1.le h.2.le, c.charge_sum_mul]

end ButterflyColumn

namespace ButterflyColumns

open DufetelleMath.Optimization

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Simultaneous physical realization of a finite allocation after subtracting its charges. -/
noncomputable def realize (nodes : I → ℝ) (columns : J → ButterflyColumn I)
    (μ : Measure ℝ) (mass : J → ℝ) (δ : ℝ) : Measure ℝ :=
  reallocateVertexMasses (μ.restrict (range nodes)ᶜ) nodes (fun i => μ.real {nodes i})
    (fun i j => (columns j).charge nodes i) mass (fun j => (columns j).realize nodes δ)

omit [Fintype I] [DecidableEq I] in
theorem eventually_fits (nodes : I → ℝ) (columns : J → ButterflyColumn I)
    (h : ∀ j, (columns j).interior nodes) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, (columns j).fits nodes δ := by
  rw [eventually_all]
  intro j
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hl : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (columns j).point - nodes (columns j).left :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (h j).1))
  have hr : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < nodes (columns j).right - (columns j).point :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (h j).2))
  filter_upwards [hp, hl, hr] with δ hp hl hr
  exact ⟨hp.le, by linarith, by linarith⟩

private theorem integrable_realization (nodes : I → ℝ) (columns : J → ButterflyColumn I)
    {μ : Measure ℝ} (mass : J → ℝ) (δ : ℝ) {f : ℝ → ℝ} (hμ : Integrable f μ) :
    Integrable f (realize nodes columns μ mass δ) := by
  apply hμ.restrict.add_measure
  apply Integrable.add_measure
  · apply integrable_finsetSum_measure.2
    intro i _
    exact (integrable_dirac (a := nodes i) (f := f) (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · apply integrable_finsetSum_measure.2
    intro j _
    exact ((columns j).integrable_realize nodes δ f).smul_measure ENNReal.ofReal_ne_top

/-- All sufficiently small physical realizations preserve the market constraints. -/
theorem admissible_realization {K : Type*} (market : OneFixingMarket K) (μ : market.Law)
    (nodes : I → ℝ) (hinj : Function.Injective nodes) (hnode : ∀ i, 0 ≤ nodes i)
    (columns : J → ButterflyColumn I) (hinterior : ∀ j, (columns j).interior nodes)
    (hstrikes : ∀ j k, market.strikes k ≤ nodes (columns j).left ∨ nodes (columns j).right ≤ market.strikes k)
    (mass : J → ℝ) (hm : ∀ j, 0 ≤ mass j)
    (hcapacity : ∀ i, (∑ j, (columns j).charge nodes i * mass j) ≤ (μ.val : Measure ℝ).real {nodes i})
    {δ : ℝ} (hfit : ∀ j, (columns j).fits nodes δ) :
    ∃ ν : market.Law, (ν.val : Measure ℝ) = realize nodes columns (μ.val : Measure ℝ) mass δ := by
  let A (i : I) (j : J) := (columns j).charge nodes i
  let Q (j : J) := (columns j).realize nodes δ
  let U := realize nodes columns (μ.val : Measure ℝ) mass δ
  let _ : ∀ j, IsProbabilityMeasure (Q j) :=
    fun j => (columns j).realize_probability nodes (hinterior j) (hfit j).1
  have hprob : IsProbabilityMeasure U :=
    reallocateVertexMasses_probability hinj A mass Q hm hcapacity (fun j => (columns j).charge_sum nodes)
  let ν : ProbabilityMeasure ℝ := ⟨U, hprob⟩
  refine ⟨⟨ν, ?_⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact reallocateVertexMasses_nonnegative _ nodes _ A mass Q
      (ae_restrict_of_ae μ.2.1) hnode
      (fun j => (columns j).realize_nonnegative nodes (hinterior j) (hfit j) (hnode _))
  · exact integrable_realization nodes columns mass δ μ.2.2.1
  · exact (integral_reallocate_preserved hinj A mass Q μ.2.2.1
      (fun j => (columns j).integrable_realize nodes δ id) hm hcapacity
      (fun j => ((columns j).realize_mean nodes (hinterior j) (hfit j).1).trans
        ((columns j).charge_mean nodes (hinterior j)).symm)).trans μ.2.2.2.1
  · intro k
    have he := integral_reallocate_preserved hinj A mass Q (integrable_putPayoff μ.2.2.1 (market.strikes k))
      (fun j => (columns j).integrable_realize nodes δ (putPayoff (market.strikes k))) hm hcapacity
      (fun j => (columns j).charge_put nodes (hinterior j) (hfit j) (hstrikes j k))
    change (market.quotes k).Contains (∫ x, putPayoff (market.strikes k) x ∂U)
    rw [show (∫ x, putPayoff (market.strikes k) x ∂U) = _ from he]
    exact μ.2.2.2.2 k

/-- The expected reward converges to the stated linear objective plus the projected payoff.
No strictly admissible finite displacement is identified with a lateral value. -/
theorem tendsto_realization_value {μ : Measure ℝ} [IsFiniteMeasure μ]
    (nodes : I → ℝ) (hinj : Function.Injective nodes)
    (columns : J → ButterflyColumn I) (hinterior : ∀ j, (columns j).interior nodes)
    (mass : J → ℝ) (hm : ∀ j, 0 ≤ mass j)
    (hcapacity : ∀ i, (∑ j, (columns j).charge nodes i * mass j) ≤ μ.real {nodes i})
    {H : ℝ → ℝ} (hμ : Integrable H μ) (reward : J → ℝ)
    (hr : ∀ j, (columns j).RewardLimit H (reward j)) :
    Tendsto (fun δ => ∫ x, H x ∂realize nodes columns μ mass δ) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ x, H x ∂μ) + ∑ j, mass j * (reward j - ∑ i, (columns j).charge nodes i * H (nodes i)))) := by
  let A (i : I) (j : J) := (columns j).charge nodes i
  let Q (δ : ℝ) (j : J) := (columns j).realize nodes δ
  have he (δ : ℝ) :
      ∫ x, H x ∂realize nodes columns μ mass δ =
        (∫ x, H x ∂μ) + ∑ j, mass j * ((∫ x, H x ∂Q δ j) - ∑ i, A i j * H (nodes i)) := by
    refine (integral_reallocateVertexMasses _ _ _ A mass (Q δ) hμ.restrict
      (fun j => (columns j).integrable_realize nodes δ H) hm hcapacity).trans ?_
    rw [integral_split_vertices hinj hμ]
  simp only [he]
  refine tendsto_const_nhds.add ?_
  apply tendsto_finsetSum
  intro j _
  exact tendsto_const_nhds.mul (((columns j).tendsto_realize_integral nodes (hinterior j) (hr j)).sub
    tendsto_const_nhds)

/-- Every feasible column allocation can be approached by genuinely admissible model prices. -/
theorem exists_realization_close {K : Type*} (market : OneFixingMarket K) (μ : market.Law)
    (nodes : I → ℝ) (hinj : Function.Injective nodes) (hnode : ∀ i, 0 ≤ nodes i)
    (columns : J → ButterflyColumn I) (hinterior : ∀ j, (columns j).interior nodes)
    (hstrikes : ∀ j k, market.strikes k ≤ nodes (columns j).left ∨ nodes (columns j).right ≤ market.strikes k)
    (mass : J → ℝ) (hm : ∀ j, 0 ≤ mass j)
    (hcapacity : ∀ i, (∑ j, (columns j).charge nodes i * mass j) ≤ (μ.val : Measure ℝ).real {nodes i})
    {H : ℝ → ℝ} (hμ : Integrable H (μ.val : Measure ℝ)) (reward : J → ℝ)
    (hr : ∀ j, (columns j).RewardLimit H (reward j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : market.Law, |market.price ν H -
      (market.price μ H + ∑ j, mass j * (reward j - ∑ i, (columns j).charge nodes i * H (nodes i)))| < ε := by
  let target := market.price μ H + ∑ j, mass j * (reward j - ∑ i, (columns j).charge nodes i * H (nodes i))
  have ht := tendsto_realization_value nodes hinj columns hinterior mass hm hcapacity hμ reward hr
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |(∫ x, H x ∂realize nodes columns (μ.val : Measure ℝ) mass δ) - target| < ε := by
    have ht' : Tendsto (fun δ => ∫ x, H x ∂realize nodes columns (μ.val : Measure ℝ) mass δ)
        (𝓝[>] (0 : ℝ)) (𝓝 target) := ht
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp ht') ε hε
  obtain ⟨δ, hclose, hfit⟩ := (he.and (eventually_fits nodes columns hinterior)).exists
  obtain ⟨ν, hν⟩ := admissible_realization market μ nodes hinj hnode columns hinterior
    hstrikes mass hm hcapacity hfit
  exact ⟨ν, by simpa [OneFixingMarket.price, hν, target] using hclose⟩

end ButterflyColumns

end DufetelleMath.MathematicalFinance
