/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PutButterfly
import DufetelleMath.MathematicalFinance.ButterflyReconstruction
import Foundations.Optimization.ButterflyBudget

/-! Extracting column masses from physical laws by local barycentric interpolation. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization

/-- A payoff fragment cut by the grid and the payoff breakpoints.
A missing column at an endpoint means zero residual payoff there.
A single physical point is encoded by equal endpoints. -/
structure ButterflyFragment (J : Type*) where
  lower : ℝ
  upper : ℝ
  leftColumn : Option J
  rightColumn : Option J

namespace ButterflyFragment

variable {J : Type*} (p : ButterflyFragment J)

/-- The endpoint values of a finite array, extended by zero to omitted grid endpoints. -/
noncomputable def interpolate (values : J → ℝ) (x : ℝ) : ℝ :=
  lowerAtomMass p.lower p.upper 1 x * p.leftColumn.elim 0 values +
    upperAtomMass p.lower p.upper 1 x * p.rightColumn.elim 0 values

/-- An affine restriction on this fragment is determined by its two extended endpoint values. -/
theorem interpolate_affine {values : J → ℝ} {a b x : ℝ}
    (hx : x ∈ Icc p.lower p.upper)
    (hl : p.leftColumn.elim 0 values = a + b * p.lower)
    (hr : p.rightColumn.elim 0 values = a + b * p.upper) :
    p.interpolate values x = a + b * x := by
  have hmass := atomMass_sum p.lower p.upper 1 x
  have hmoment := atomMass_moment (show p.lower * 1 ≤ x by simpa using hx.1)
    (show x ≤ p.upper * 1 by simpa using hx.2)
  rw [interpolate, hl, hr]
  linear_combination a * hmass + b * hmoment

/-- One-sided columns at subcell endpoints respect the affine vertex capacity throughout the fragment. -/
theorem interpolate_le_affine {values : J → ℝ} {a b x : ℝ}
    (hx : x ∈ Icc p.lower p.upper)
    (hl : p.leftColumn.elim 0 values ≤ a + b * p.lower)
    (hr : p.rightColumn.elim 0 values ≤ a + b * p.upper) :
    p.interpolate values x ≤ a + b * x := by
  have horder := hx.1.trans hx.2
  have hlow := lowerAtomMass_nonneg horder (show (0 : ℝ) ≤ 1 by norm_num)
    (by simpa using hx.2 : x ≤ p.upper * 1)
  have hupp := upperAtomMass_nonneg horder (by simpa using hx.1 : p.lower * 1 ≤ x)
  have hmass := atomMass_sum p.lower p.upper 1 x
  have hmoment := atomMass_moment (show p.lower * 1 ≤ x by simpa using hx.1)
    (show x ≤ p.upper * 1 by simpa using hx.2)
  calc
    _ ≤ lowerAtomMass p.lower p.upper 1 x * (a + b * p.lower) +
        upperAtomMass p.lower p.upper 1 x * (a + b * p.upper) :=
      add_le_add (mul_le_mul_of_nonneg_left hl hlow) (mul_le_mul_of_nonneg_left hr hupp)
    _ = _ := by linear_combination a * hmass + b * hmoment

variable [DecidableEq J] [Fintype J]

/-- Assign the barycentric weights to the specified column indices. -/
noncomputable def weight (j : J) (x : ℝ) : ℝ :=
  (if p.leftColumn = some j then lowerAtomMass p.lower p.upper 1 x else 0) +
  (if p.rightColumn = some j then upperAtomMass p.lower p.upper 1 x else 0)

omit [Fintype J] in
theorem weight_measurable (j : J) : Measurable (p.weight j) := by
  classical
  unfold weight lowerAtomMass upperAtomMass
  split_ifs <;> fun_prop

omit [Fintype J] in
theorem weight_bounds (j : J) {x : ℝ} (hx : x ∈ Icc p.lower p.upper) :
    0 ≤ p.weight j x ∧ p.weight j x ≤ 1 := by
  have horder := hx.1.trans hx.2
  have hl := lowerAtomMass_nonneg horder (show (0 : ℝ) ≤ 1 by norm_num)
    (by simpa using hx.2 : x ≤ p.upper * 1)
  have hu := upperAtomMass_nonneg horder (by simpa using hx.1 : p.lower * 1 ≤ x)
  have hs := atomMass_sum p.lower p.upper 1 x
  unfold weight
  split_ifs <;> constructor <;> linarith

theorem weighted_sum (values : J → ℝ) (x : ℝ) :
    ∑ j, p.weight j x * values j = p.interpolate values x := by
  cases h₁ : p.leftColumn <;> cases h₂ : p.rightColumn <;>
    simp [weight, interpolate, h₁, h₂, add_mul, Finset.sum_add_distrib, ite_mul]

end ButterflyFragment

namespace ButterflyForward

variable {I J L : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

private noncomputable def weights (label : ℝ → L) (fragment : L → Option (ButterflyFragment J))
    (j : J) (x : ℝ) : ℝ :=
  (fragment (label x)).elim 0 (fun p => p.weight j x)

omit [Fintype J] in
private theorem measurable_weights {label : ℝ → L} (hlabel : Measurable label)
    (fragment : L → Option (ButterflyFragment J)) (j : J) : Measurable (weights label fragment j) := by
  classical
  let f (i : L) (x : ℝ) : ℝ := (fragment i).elim 0 (fun p => p.weight j x)
  have hm (i : L) : Measurable (f i) := by
    cases h : fragment i
    · simp [f, h]
    · simpa only [f, h, Option.elim_some] using ButterflyFragment.weight_measurable _ j
  have heq : weights label fragment j = fun x =>
      ∑ i : L, (label ⁻¹' {i}).indicator (f i) x := by
    funext x
    rw [Finset.sum_eq_single (label x)]
    · simp [weights, f]
    · intro i _ hi
      apply Set.indicator_of_notMem
      simpa [eq_comm] using hi
    · simp
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    (hm i).indicator (hlabel (measurableSet_singleton i))

omit [Fintype I] in
/-- The measured column weights form a feasible resource allocation and recover the physical payoff integral.
Unassigned fragments must have zero residual payoff. The local upper bound on row charges
is established by interpolating the adjacent affine butterfly hats. -/
theorem exists_column_allocation {μ : Measure ℝ} [IsFiniteMeasure μ]
    (label : ℝ → L) (hlabel : Measurable label)
    (fragment : L → Option (ButterflyFragment J))
    (A : I → J → ℝ) (reward : J → ℝ) (hat : I → ℝ → ℝ) (payoff : ℝ → ℝ)
    (hhat : ∀ i, Integrable (hat i) μ)
    (hlocal : ∀ᵐ x ∂μ, match fragment (label x) with
      | none => payoff x = 0 ∧ ∀ i, 0 ≤ hat i x
      | some p => x ∈ Icc p.lower p.upper ∧ payoff x = p.interpolate reward x ∧
          ∀ i, p.interpolate (A i) x ≤ hat i x) :
    ∃ t : J → ℝ, (∀ j, 0 ≤ t j) ∧ (∀ i, multiply A t i ≤ ∫ x, hat i x ∂μ) ∧
      (∫ x, payoff x ∂μ) = dot reward t := by
  let w := weights label fragment
  let t (j : J) := ∫ x, w j x ∂μ
  have hw (j : J) : ∀ᵐ x ∂μ, 0 ≤ w j x ∧ w j x ≤ 1 := hlocal.mono fun x hx => by
    cases h : fragment (label x) with
    | none => simp [w, weights, h]
    | some p =>
      rw [h] at hx
      simpa [w, weights, h] using p.weight_bounds j hx.1
  have hi (j : J) : Integrable (w j) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_weights hlabel fragment j).aestronglyMeasurable
      ((hw j).mono fun _ hx => by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hsum (values : J → ℝ) :
      ∫ x, (∑ j, values j * w j x) ∂μ = ∑ j, values j * t j := by
    rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul (values j))]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  refine ⟨t, fun j => integral_nonneg_of_ae ((hw j).mono fun _ hx => hx.1), ?_, ?_⟩
  · intro i
    have hc : ∀ᵐ x ∂μ, (∑ j, A i j * w j x) ≤ hat i x := hlocal.mono fun x hx => by
      cases h : fragment (label x) with
      | none =>
        rw [h] at hx
        simpa [w, weights, h] using hx.2 i
      | some p =>
        rw [h] at hx
        simpa only [w, weights, h, Option.elim_some, mul_comm (A i _), p.weighted_sum] using hx.2.2 i
    change (∑ j, A i j * t j) ≤ _
    rw [← hsum (A i)]
    exact integral_mono_ae (integrable_finsetSum Finset.univ fun j _ => (hi j).const_mul _) (hhat i) hc
  · have hp : payoff =ᵐ[μ] fun x => ∑ j, reward j * w j x := hlocal.mono fun x hx => by
      cases h : fragment (label x) with
      | none =>
        rw [h] at hx
        simpa [w, weights, h] using hx.1
      | some p =>
        rw [h] at hx
        simpa only [w, weights, h, Option.elim_some, mul_comm (reward _), p.weighted_sum] using hx.2.1
    rw [integral_congr_ae hp]
    exact hsum reward

end ButterflyForward

end DufetelleMath.MathematicalFinance
