/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.NoncompactFibreKernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Higher derivatives of separated kernels on noncompact fibres. -/

open Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.Analysis

/-- A dominated local family of successive fibre jets identifies each
derivative of the integrated function on the open price band. -/
theorem iteratedDeriv_integral_of_dominated_fibre_jets
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (S : Set ℝ) (hS : IsOpen S) (F : ℕ → ℝ → Y → ℝ) (n : ℕ)
    (hInt : ∀ k ≤ n, ∀ x ∈ S, Integrable (F k x) ν)
    (B : ℕ → Y → ℝ) (hB : ∀ k < n, Integrable (B k) ν)
    (hBound : ∀ k < n, ∀ᵐ y ∂ν, ∀ x ∈ S, ‖F (k+1) x y‖ ≤ B k y)
    (hJet : ∀ k < n, ∀ᵐ y ∂ν, ∀ x ∈ S, HasDerivAt (fun z => F k z y) (F (k+1) x y) x) :
    ∀ k ≤ n, ∀ x ∈ S,
      iteratedDeriv k (fun z => ∫ y, F 0 z y ∂ν) x = ∫ y, F k x y ∂ν := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk x hx
    have hSx : ∀ᶠ z in 𝓝 x, z ∈ S := hS.mem_nhds hx
    have hk' : k < n := hk
    have hInt₀ := hInt k hk'.le x hx
    have hInt₁ := hInt (k+1) hk x hx
    have hm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F k z) ν :=
      hSx.mono fun z hz => (hInt k hk'.le z hz).aestronglyMeasurable
    have hDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hSx hm hInt₀
      hInt₁.aestronglyMeasurable (hBound k hk') (hB k hk') (hJet k hk')).2
    have hEq : iteratedDeriv k (fun z => ∫ y, F 0 z y ∂ν) =ᶠ[𝓝 x] fun z => ∫ y, F k z y ∂ν :=
      hSx.mono fun z hz => ih hk'.le z hz
    rw [iteratedDeriv_succ,hEq.deriv_eq,hDeriv.deriv]

/-- In the (n)-th price derivative of a separated fibre kernel, the
only term containing the (n)-th derivative of the input is the
original kernel applied to that derivative. Removing it leaves the
sum over positive total derivative order on kernel coefficients. -/
theorem noncompactFibreKernel_iteratedDeriv_x_sub
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (A B u : ℝ → Y → ℝ) (n : ℕ) (x : ℝ) (y : Y)
    (hA : ContDiffAt ℝ n (fun t => A t y) x)
    (hM : ContDiffAt ℝ n (fun t => ∫ z, B t z*u t z ∂ν) x)
    (hB : ∀ z, ContDiffAt ℝ n (fun t => B t z) x)
    (hu : ∀ z, ContDiffAt ℝ n (fun t => u t z) x)
    (hDiffM : ∀ m ≤ n,
      iteratedDeriv m (fun t => ∫ z, B t z*u t z ∂ν) x =
        ∫ z, iteratedDeriv m (fun t => B t z*u t z) x ∂ν)
    (hInt : ∀ m ≤ n, ∀ j ≤ m, Integrable
      (fun z => iteratedDeriv j (fun t => B t z) x *
        iteratedDeriv (m-j) (fun t => u t z) x) ν) :
    let K := fun i j k =>
      iteratedDeriv i (fun t => A t y) x *
        ∫ z, iteratedDeriv j (fun t => B t z) x * iteratedDeriv k (fun t => u t z) x ∂ν
    iteratedDeriv n (fun t => noncompactFibreKernel ν A B u t y) x - K 0 0 n =
      (∑ j ∈ Finset.range n, (n.choose (j+1) : ℝ) * K 0 (j+1) (n-(j+1))) +
      ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) *
        ∑ j ∈ Finset.range (n-i), ((n-(i+1)).choose j : ℝ) * K (i+1) j (n-(i+1)-j) := by
  intro K
  have hMFormula (m : ℕ) (hm : m ≤ n) :
      iteratedDeriv m (fun t => ∫ z, B t z*u t z ∂ν) x =
        ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) *
          ∫ z, iteratedDeriv j (fun t => B t z) x * iteratedDeriv (m-j) (fun t => u t z) x ∂ν := by
    rw [hDiffM m hm]
    simp_rw [iteratedDeriv_fun_mul ((hB _).of_le (by exact_mod_cast hm))
      ((hu _).of_le (by exact_mod_cast hm)),mul_assoc]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro j hj
      exact (hInt m hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).const_mul _
  have hPositiveOuter :
      (∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * iteratedDeriv (i+1) (fun t => A t y) x *
        iteratedDeriv (n-(i+1)) (fun t => ∫ z, B t z*u t z ∂ν) x) =
      ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) *
        ∑ j ∈ Finset.range (n-i), ((n-(i+1)).choose j : ℝ) * K (i+1) j (n-(i+1)-j) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hIndex : n-(i+1)+1 = n-i := by
      have := Finset.mem_range.mp hi
      omega
    rw [hMFormula _ (Nat.sub_le _ _),hIndex,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [K]
    ring
  have hZeroOuter :
      A x y * iteratedDeriv n (fun t => ∫ z, B t z*u t z ∂ν) x =
      (∑ j ∈ Finset.range n, (n.choose (j+1) : ℝ) * K 0 (j+1) (n-(j+1))) + K 0 0 n := by
    rw [hMFormula n le_rfl,Finset.sum_range_succ',mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      simp only [K,iteratedDeriv_zero]
      ring
    · simp [K]
  change iteratedDeriv n (fun t => A t y * ∫ z, B t z*u t z ∂ν) x - K 0 0 n = _
  rw [iteratedDeriv_fun_mul hA hM,Finset.sum_range_succ',hPositiveOuter]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,Nat.sub_zero]
  rw [hZeroOuter]
  ring

/-- Repeated integration by parts on an axis of a noncompact fibre
transfers every input derivative to the inside kernel coefficient.
Integrability of the intervening products removes all boundary terms. -/
theorem noncompactFibreKernel_integral_mul_higherDeriv_eq
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (n : ℕ) (b u : ℕ → ℝ × Y → ℝ)
    (hb : ∀ k < n, ∀ᵐ v ∂ν, ∀ z, HasDerivAt (fun r => b k (r,v)) (b (k+1) (z,v)) z)
    (hu : ∀ k < n, ∀ᵐ v ∂ν, ∀ z, HasDerivAt (fun r => u k (r,v)) (u (k+1) (z,v)) z)
    (hInt : ∀ i j, i+j ≤ n → Integrable (b i*u j) (volume.prod ν)) :
    (∫ p, b 0 p*u n p ∂volume.prod ν) = (-1:ℝ)^n * ∫ p, b n p*u 0 p ∂volume.prod ν := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have hNext := ih (fun k => b (k+1))
      (fun k hk => by simpa only [Nat.add_assoc] using hb (k+1) (by omega))
      (fun k hk => hu k (by omega))
      (fun i j hij => hInt (i+1) j (by omega))
    have h := noncompactFibreKernel_integral_mul_deriv_eq_neg ν (hb 0 (by omega)) (hu n (by omega))
      (hInt 0 n (by omega)) (hInt 0 (n+1) (by omega)) (hInt 1 n (by omega))
    rw [h]
    change -(∫ p, b 1 p*u n p ∂volume.prod ν) = _
    rw [hNext,pow_succ]
    ring

/-- For any order in a single factor coordinate, the separated-kernel
commutator has derivatives only on the two coefficients. -/
theorem noncompactFibreKernel_iteratedDeriv_z_sub
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (n : ℕ) (a : ℝ × Y → ℝ) (b u : ℕ → ℝ × Y → ℝ) (z : ℝ) (y : Y)
    (hb : ∀ k < n, ∀ᵐ v ∂ν, ∀ z, HasDerivAt (fun r => b k (r,v)) (b (k+1) (z,v)) z)
    (hu : ∀ k < n, ∀ᵐ v ∂ν, ∀ z, HasDerivAt (fun r => u k (r,v)) (u (k+1) (z,v)) z)
    (hInt : ∀ i j, i+j ≤ n → Integrable (b i*u j) (volume.prod ν)) :
    iteratedDeriv n (fun r => a (r,y) * ∫ p, b 0 p*u 0 p ∂volume.prod ν) z -
      a (z,y) * (∫ p, b 0 p*u n p ∂volume.prod ν) =
      iteratedDeriv n (fun r => a (r,y)) z * (∫ p, b 0 p*u 0 p ∂volume.prod ν) -
        (-1:ℝ)^n*a (z,y)*(∫ p, b n p*u 0 p ∂volume.prod ν) := by
  rw [iteratedDeriv_mul_const_field,
    noncompactFibreKernel_integral_mul_higherDeriv_eq ν n b u hb hu hInt]
  ring

end DufetelleMath.Analysis
