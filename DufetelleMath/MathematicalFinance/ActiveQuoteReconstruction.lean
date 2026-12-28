/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Finite-dimensional reconstruction and the pointwise Dupire derivative. -/

open scoped Matrix Topology

namespace DufetelleMath.MathematicalFinance

/-- Independent active constraint rows and a positive definite quadratic
form make the homogeneous active KKT system injective. -/
theorem activeQuoteKKT_kernel_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (G : Matrix κ ι ℝ)
    (hQ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x))
    (hG : Function.Injective fun z : κ → ℝ => Gᵀ *ᵥ z)
    (x : ι → ℝ) (z : κ → ℝ) (hx : Q *ᵥ x = Gᵀ *ᵥ z)
    (hGx : G *ᵥ x = 0) : x = 0 ∧ z = 0 := by
  have hx₀ : x = 0 := by
    by_contra hne
    have hpos := hQ x hne
    rw [hx, Matrix.dotProduct_transpose_mulVec, hGx, dotProduct_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hG₀ : Gᵀ *ᵥ z = Gᵀ *ᵥ 0 := by
    simpa only [hx₀, Matrix.mulVec_zero] using hx.symm
  exact ⟨hx₀, hG hG₀⟩

/-- The linear system for a fixed set of active reconstruction constraints. -/
def activeQuoteKKTMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) :
    ((ι → ℝ) × (κ → ℝ)) →ₗ[ℝ] ((ι → ℝ) × (κ → ℝ)) :=
  let first := LinearMap.fst ℝ (ι → ℝ) (κ → ℝ)
  let second := LinearMap.snd ℝ (ι → ℝ) (κ → ℝ)
  ((Q.mulVecLin.comp first) - (Gᵀ.mulVecLin.comp second)).prod (G.mulVecLin.comp first)

/-- The fixed active system is invertible. Its inverse depends linearly
on simultaneous changes in the price source and the active targets. -/
noncomputable def activeQuoteKKTEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (G : Matrix κ ι ℝ)
    (hQ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x))
    (hG : Function.Injective fun z : κ → ℝ => Gᵀ *ᵥ z) :
    ((ι → ℝ) × (κ → ℝ)) ≃ₗ[ℝ] ((ι → ℝ) × (κ → ℝ)) := by
  refine LinearEquiv.ofInjectiveEndo (activeQuoteKKTMap Q G) (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,z⟩ hh
  have h₁ : Q *ᵥ x - Gᵀ *ᵥ z = 0 := congrArg Prod.fst hh
  have h₂ : G *ᵥ x = 0 := congrArg Prod.snd hh
  have hz := activeQuoteKKT_kernel_eq_zero Q G hQ hG x z (sub_eq_zero.mp h₁) h₂
  exact Prod.ext hz.1 hz.2

/-- The objective difference at a stationary point with active constraints
is the sum of a quadratic term and the multiplier times the slack. -/
theorem activeQuoteKKT_objective_difference {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (hQ : Q.IsSymm)
    (d w v : ι → ℝ) (r z : κ → ℝ)
    (hw : Q *ᵥ w - d = Gᵀ *ᵥ z) (hactive : G *ᵥ w = r) :
    ((v ⬝ᵥ (Q *ᵥ v))/2 - d ⬝ᵥ v) - ((w ⬝ᵥ (Q *ᵥ w))/2 - d ⬝ᵥ w) =
      ((v-w) ⬝ᵥ (Q *ᵥ (v-w)))/2 + z ⬝ᵥ (G *ᵥ v - r) := by
  let h := v-w
  have he : v = w+h := by dsimp only [h]; abel
  have hlinear : ((Q *ᵥ w - d) ⬝ᵥ h) = z ⬝ᵥ (G *ᵥ v - r) := by
    rw [hw, dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
    dsimp only [h]
    rw [Matrix.mulVec_sub, hactive]
  change ((v ⬝ᵥ (Q *ᵥ v))/2 - d ⬝ᵥ v) - ((w ⬝ᵥ (Q *ᵥ w))/2 - d ⬝ᵥ w) =
    (h ⬝ᵥ (Q *ᵥ h))/2 + z ⬝ᵥ (G *ᵥ v - r)
  rw [← hlinear, he]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct]
  rw [hQ.dotProduct_mulVec_comm (x := w) (y := h), dotProduct_comm (Q *ᵥ w) h]
  ring

/-- Nonnegative multipliers on the active constraints and strict
positivity of the quadratic form certify the unique optimum. -/
theorem activeQuoteKKT_strict_minimum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (hQ : Q.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x))
    (d w v : ι → ℝ) (r z : κ → ℝ)
    (hw : Q *ᵥ w - d = Gᵀ *ᵥ z) (hactive : G *ᵥ w = r)
    (hz : ∀ i, 0 ≤ z i) (hv : ∀ i, r i ≤ (G *ᵥ v) i) (hne : v ≠ w) :
    (w ⬝ᵥ (Q *ᵥ w))/2 - d ⬝ᵥ w < (v ⬝ᵥ (Q *ᵥ v))/2 - d ⬝ᵥ v := by
  have hdiff := activeQuoteKKT_objective_difference Q G hQ d w v r z hw hactive
  have hquad := hpos (v-w) (sub_ne_zero.mpr hne)
  have hslack : 0 ≤ z ⬝ᵥ (G *ᵥ v - r) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sub_nonneg.mpr (hv i))
  linarith only [hdiff, hquad, hslack]

/-- Strictly positive active multipliers and inactive slacks are preserved
in a neighborhood when all coordinates depend continuously on the quotes. -/
theorem activeQuoteKKT_eventually_strict {P κ ζ : Type*} [TopologicalSpace P] [Finite κ] [Finite ζ]
    (z : P → κ → ℝ) (slack : P → ζ → ℝ) (q : P)
    (hz : ∀ i, ContinuousAt (fun p => z p i) q)
    (hs : ∀ j, ContinuousAt (fun p => slack p j) q)
    (hzq : ∀ i, 0 < z q i) (hsq : ∀ j, 0 < slack q j) :
    ∀ᶠ p in 𝓝 q, (∀ i, 0 < z p i) ∧ (∀ j, 0 < slack p j) := by
  have A : ∀ᶠ p in 𝓝 q, ∀ i, 0 < z p i :=
    Filter.eventually_all.mpr fun i => continuousAt_const.eventually_lt (hz i) (hzq i)
  have B : ∀ᶠ p in 𝓝 q, ∀ j, 0 < slack p j :=
    Filter.eventually_all.mpr fun j => continuousAt_const.eventually_lt (hs j) (hsq j)
  exact A.and B

/-- The scalar constrained reconstruction projects the quote onto the
positive half-line and strictly improves every other feasible candidate. -/
theorem nonnegativeQuoteReconstruction_strict_minimum
    (z x : ℝ) (hx : 0 ≤ x) (hne : x ≠ max z 0) :
    (max z 0 - z)^2 < (x-z)^2 := by
  by_cases hz : 0 ≤ z
  · rw [max_eq_left hz, sub_self, zero_pow (by decide)]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (by simpa only [max_eq_left hz] using hne))
  · rw [max_eq_right (le_of_not_ge hz)] at *
    have hx' : 0 < x := lt_of_le_of_ne hx hne.symm
    nlinarith only [sq_nonneg x, mul_pos hx' (neg_pos.mpr (lt_of_not_ge hz))]

/-- At the change of active set, the scalar reconstruction can fail to
have a Fréchet derivative. -/
theorem nonnegativeQuoteReconstruction_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (fun z : ℝ => max z 0) 0 := by
  intro h
  apply not_differentiableAt_abs_zero
  have he : (abs : ℝ → ℝ) = fun z => 2 * max z 0 - z := by
    funext z
    by_cases hz : 0 ≤ z
    · simp only [abs_of_nonneg hz, max_eq_left hz]
      ring
    · simp only [abs_of_neg (lt_of_not_ge hz), max_eq_right (le_of_not_ge hz), mul_zero, zero_sub]
  rw [he]
  have hc : DifferentiableAt ℝ (fun _ : ℝ => (2 : ℝ)) 0 := differentiableAt_const 2
  exact (hc.mul h).sub differentiableAt_id

/-- The pointwise variance map for a strike K and the two derivatives of
the call price used in the Dupire quotient. -/
noncomputable def dupireVarianceFromJets (K Ut UKK : ℝ) : ℝ := 2 * Ut / (K^2 * UKK)

/-- The pointwise differential of the Dupire map in the direction of a
price perturbation. Positivity of strike and curvature suffices. -/
theorem hasDerivAt_dupireVarianceFromJets {K Ut UKK Ht HKK : ℝ}
    (hK : 0 < K) (hKK : 0 < UKK) :
    HasDerivAt (fun e : ℝ => dupireVarianceFromJets K (Ut + e*Ht) (UKK + e*HKK))
      (2 * Ht / (K^2 * UKK) - dupireVarianceFromJets K Ut UKK * HKK / UKK) 0 := by
  have ht : HasDerivAt (fun e : ℝ => Ut + e*Ht) Ht 0 := by
    simpa only [one_mul, id_eq] using
      HasDerivAt.const_add Ut ((hasDerivAt_id (0 : ℝ)).mul_const Ht)
  have hkk : HasDerivAt (fun e : ℝ => UKK + e*HKK) HKK 0 := by
    simpa only [one_mul, id_eq] using
      HasDerivAt.const_add UKK ((hasDerivAt_id (0 : ℝ)).mul_const HKK)
  have hd : K^2 * (UKK + 0*HKK) ≠ 0 := by
    simpa only [zero_mul, add_zero] using (mul_ne_zero (pow_ne_zero _ hK.ne') hKK.ne')
  have h := (ht.const_mul 2).div (hkk.const_mul (K^2)) hd
  convert h using 1
  · rfl
  · simp only [dupireVarianceFromJets, zero_mul, add_zero]
    field_simp [hK.ne', hKK.ne']

end DufetelleMath.MathematicalFinance
