/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ButterflyPricing

/-! Simultaneous atom maxima for separated butterfly cells. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization

namespace ButterflyColumn

variable {I : Type*} [DecidableEq I] (c : ButterflyColumn I) (nodes : I → ℝ)

/-- The two endpoint charges are the two opposite distances divided by the cell width. -/
theorem charge_endpoints (h : c.interior nodes) :
    let a := c.point - nodes c.left
    let b := nodes c.right - c.point
    c.charge nodes c.left = b / (a + b) ∧ c.charge nodes c.right = a / (a + b) := by
  dsimp only
  have hw : nodes c.left < nodes c.right := h.1.trans h.2
  have hidx : c.left ≠ c.right := fun e => hw.ne (congrArg nodes e)
  have he : c.point - nodes c.left + (nodes c.right - c.point) = nodes c.right - nodes c.left := by ring
  rw [he]
  constructor
  · simp [charge, hidx, lowerAtomMass, upperAtomMass, hw.ne]
    apply (eq_div_iff (sub_ne_zero.mpr hw.ne')).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hw.ne')]
    ring
  · simp [charge, hidx.symm, upperAtomMass, hw.ne]

/-- The mass bound from the two charges is the four-strike formula. -/
theorem mass_le_iff (h : c.interior nodes) (capacity : I → ℝ) (mass : ℝ) :
    let a := c.point - nodes c.left
    let b := nodes c.right - c.point
    (c.charge nodes c.left * mass ≤ capacity c.left ∧
      c.charge nodes c.right * mass ≤ capacity c.right) ↔
    mass ≤ ButterflyBudget.availableMass a b (capacity c.left) (capacity c.right) := by
  dsimp only
  obtain ⟨hl, hr⟩ := c.charge_endpoints nodes h
  rw [hl, hr]
  exact ButterflyBudget.resource_constraints_iff_le_availableMass (sub_pos.mpr h.1) (sub_pos.mpr h.2)

end ButterflyColumn

namespace ButterflyColumns

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The maximum mass at an individual threshold with fixed grid prices. -/
noncomputable def individualMass (nodes : I → ℝ) (capacity : I → ℝ) (c : ButterflyColumn I) : ℝ :=
  ButterflyBudget.availableMass (c.point - nodes c.left) (nodes c.right - c.point)
    (capacity c.left) (capacity c.right)

/-- A probability mass present at a point consumes the expectation of any
nonnegative integrable resource used by the point. -/
private theorem atom_mul_le_expected_resource (μ : Measure ℝ) (p : ℝ → ℝ) (x : ℝ)
    (hi : Integrable p μ) (hn : ∀ y, 0 ≤ p y) :
    p x * μ.real {x} ≤ ∫ y, p y ∂μ := by
  have h := setIntegral_le_integral (s := ({x} : Set ℝ)) hi (Filter.Eventually.of_forall hn)
  rwa [integral_singleton, smul_eq_mul, mul_comm] at h

omit [Fintype I] in
/-- Simultaneous placement of all the individual masses is feasible when
no two active cells share a vertex. -/
theorem independent_mass_feasible (nodes : I → ℝ) (columns : J → ButterflyColumn I)
    (hinterior : ∀ j, (columns j).interior nodes) (capacity : I → ℝ) (hc : ∀ i, 0 ≤ capacity i)
    (hdisj : ∀ j k, j ≠ k → Disjoint ({(columns j).left, (columns j).right} : Set I)
      {(columns k).left, (columns k).right}) :
    let mass (j : J) := individualMass nodes capacity (columns j)
    (∀ j, 0 ≤ mass j) ∧ ∀ i, (∑ j, (columns j).charge nodes i * mass j) ≤ capacity i := by
  dsimp only
  have hcharge (j : J) := (columns j).mass_le_iff nodes (hinterior j) capacity
  constructor
  · intro j
    exact (hcharge j 0).mp (by simpa using And.intro (hc (columns j).left) (hc (columns j).right))
  · intro i
    classical
    by_cases h : ∃ j, i ∈ ({(columns j).left, (columns j).right} : Set I)
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single j]
      · have hb := (hcharge j _).mpr le_rfl
        rcases (show i = (columns j).left ∨ i = (columns j).right by simpa using hj) with rfl | rfl
        · exact hb.1
        · exact hb.2
      · intro k _ hkj
        have hk (hk : i ∈ ({(columns k).left, (columns k).right} : Set I)) : False :=
          Set.disjoint_left.mp (hdisj j k hkj.symm) hj hk
        have hkl : i ≠ (columns k).left := fun e => hk (by simp [e])
        have hkr : i ≠ (columns k).right := fun e => hk (by simp [e])
        simp [ButterflyColumn.charge, hkl, hkr]
      · simp
    · have he (j : J) : (columns j).charge nodes i = 0 := by
        have hj : i ∉ ({(columns j).left, (columns j).right} : Set I) := fun hi => h ⟨j, hi⟩
        simp [ButterflyColumn.charge, not_or.mp (by simpa using hj)]
      simpa [he] using hc i

/-- Each deposited point mass is present as a submeasure of the reallocated law. -/
private theorem point_le_realized (nodes : I → ℝ)
    (columns : J → ButterflyColumn I) (μ : Measure ℝ) (mass : J → ℝ)
    (hpoint : ∀ j, (columns j).side = .point) (hn : ∀ j, 0 ≤ mass j) (j : J)
    [IsFiniteMeasure (realize nodes columns μ mass 0)] :
    mass j ≤ (realize nodes columns μ mass 0).real {(columns j).point} := by
  let s : Set ℝ := {(columns j).point}
  have hs : MeasurableSet s := measurableSet_singleton _
  let ν := realize nodes columns μ mass 0
  have hfinite : ν s ≠ ∞ := measure_ne_top _ _
  have he : (columns j).realize nodes 0 = Measure.dirac (columns j).point := by
    simp [ButterflyColumn.realize, hpoint, barycentricMeasure, upperAtomMass, lowerAtomMass]
  have hμ : ENNReal.ofReal (mass j) ≤ ν s := by
    unfold ν realize reallocateVertexMasses
    simp only [Measure.add_apply, Measure.finsetSum_apply]
    have hb : (ENNReal.ofReal (mass j) • (columns j).realize nodes 0) s ≤
        ∑ k, (ENNReal.ofReal (mass k) • (columns k).realize nodes 0) s :=
      Finset.single_le_sum (f := fun k => (ENNReal.ofReal (mass k) • (columns k).realize nodes 0) s)
        (fun _ _ => zero_le) (Finset.mem_univ j)
    have hp : (ENNReal.ofReal (mass j) • (columns j).realize nodes 0) s = ENNReal.ofReal (mass j) := by
      rw [he, Measure.smul_apply, Measure.dirac_apply' _ hs]
      simp [s]
    rw [hp] at hb
    apply hb.trans
    rw [← add_assoc]
    exact le_add_self
  exact (ENNReal.toReal_ofReal (hn j)).symm.trans_le (ENNReal.toReal_mono hfinite hμ)

/-- Under disjoint vertex constraints a single admissible law simultaneously
maximizes the atom at each threshold. The hats give the upper estimate for
arbitrary laws, and reconstruction spends all the allowed mass. -/
theorem exists_maximum_atoms {K : Type*} (market : OneFixingMarket K) (baseline : market.Law)
    (nodes : I → ℝ) (hinj : Function.Injective nodes) (hnode : ∀ i, 0 ≤ nodes i)
    (columns : J → ButterflyColumn I) (hinterior : ∀ j, (columns j).interior nodes)
    (hstrikes : ∀ j k, market.strikes k ≤ nodes (columns j).left ∨ nodes (columns j).right ≤ market.strikes k)
    (hpoint : ∀ j, (columns j).side = .point)
    (hdisj : ∀ j k, j ≠ k → Disjoint ({(columns j).left, (columns j).right} : Set I)
      {(columns k).left, (columns k).right})
    (hat : I → ℝ → ℝ) (hnonneg : ∀ i x, 0 ≤ hat i x)
    (hhat : ∀ (μ : market.Law) i, Integrable (hat i) (μ.val : Measure ℝ))
    (hcap : ∀ (μ : market.Law) i,
      (∫ x, hat i x ∂(μ.val : Measure ℝ)) = (baseline.val : Measure ℝ).real {nodes i})
    (hweights : ∀ j, (columns j).charge nodes (columns j).left ≤ hat (columns j).left (columns j).point ∧
      (columns j).charge nodes (columns j).right ≤ hat (columns j).right (columns j).point) :
    let targetMass (j : J) := individualMass nodes (fun i => (baseline.val : Measure ℝ).real {nodes i}) (columns j)
    ∃ ν : market.Law, (∀ j, (ν.val : Measure ℝ).real {(columns j).point} = targetMass j) ∧
      ∀ (μ : market.Law) j, (μ.val : Measure ℝ).real {(columns j).point} ≤ targetMass j := by
  dsimp only
  let q (i : I) := (baseline.val : Measure ℝ).real {nodes i}
  let mass (j : J) := individualMass nodes q (columns j)
  have hupper (μ : market.Law) (j : J) : (μ.val : Measure ℝ).real {(columns j).point} ≤ mass j := by
    apply ((columns j).mass_le_iff nodes (hinterior j) q _).mp
    have hb (i : I) : hat i (columns j).point * (μ.val : Measure ℝ).real {(columns j).point} ≤ q i :=
      (atom_mul_le_expected_resource _ (hat i) _ (hhat μ i) (hnonneg i)).trans_eq (hcap μ i)
    exact ⟨(mul_le_mul_of_nonneg_right (hweights j).1 measureReal_nonneg).trans (hb _),
      (mul_le_mul_of_nonneg_right (hweights j).2 measureReal_nonneg).trans (hb _)⟩
  obtain ⟨hm, hbudget⟩ := independent_mass_feasible nodes columns hinterior q (fun _ => measureReal_nonneg) hdisj
  have hfit (j : J) : (columns j).fits nodes 0 := by
    simpa [ButterflyColumn.fits] using And.intro (hinterior j).1.le (hinterior j).2.le
  obtain ⟨ν, hν⟩ := admissible_realization market baseline nodes hinj hnode columns hinterior
    hstrikes mass hm hbudget hfit
  let _ : IsFiniteMeasure (realize nodes columns (baseline.val : Measure ℝ) mass 0) :=
    hν ▸ inferInstanceAs (IsFiniteMeasure (ν.val : Measure ℝ))
  refine ⟨ν, fun j => le_antisymm (hupper ν j) ?_, hupper⟩
  rw [hν]
  exact point_le_realized nodes columns _ mass hpoint hm j

end ButterflyColumns

end DufetelleMath.MathematicalFinance
