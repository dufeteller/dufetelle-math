/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevLobattoTensorTermwiseDerivative

/-! Read the actual mixed derivatives of a tensor Chebyshev series. -/

open Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The order-`(i,j)` derivative series after independent index maps in both directions. -/
noncomputable def chebyshevTensorDerivativeSeries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : ℕ × ℕ → E) (u v : ℕ → ℕ) (i j : ℕ) (x y : ℝ) : E :=
  ∑' k : ℕ × ℕ, (chebyshevDerivativeMode i (u k.1) x*chebyshevDerivativeMode j (v k.2) y) • coeff k

/-- Exchange the two coordinates of the coefficient series. -/
theorem chebyshevTensorDerivativeSeries_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : ℕ × ℕ → E) (u v : ℕ → ℕ) (i j : ℕ) (x y : ℝ) :
    chebyshevTensorDerivativeSeries (coeff ∘ Prod.swap) v u j i y x =
      chebyshevTensorDerivativeSeries coeff u v i j x y := by
  unfold chebyshevTensorDerivativeSeries
  let F (k : ℕ × ℕ) := (chebyshevDerivativeMode i (u k.1) x*chebyshevDerivativeMode j (v k.2) y) • coeff k
  calc
    _ = ∑' k : ℕ × ℕ, F ((Equiv.prodComm ℕ ℕ) k) := tsum_congr fun k => by
      dsimp only [F,Function.comp_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
      rw [mul_comm]
    _ = ∑' k : ℕ × ℕ, F k := (Equiv.prodComm ℕ ℕ).tsum_eq F

/-- The second coordinate derivative has the analogous termwise formula. -/
theorem hasDerivAt_chebyshevTensorSeries_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (coeff : ℕ × ℕ → E) {q M : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hcoeff : ∀ k : ℕ × ℕ, ‖coeff k‖ ≤ 4*M*q^(k.1+k.2))
    (u v : ℕ → ℕ) (hu : ∀ k, u k ≤ k) (hv : ∀ k, v k ≤ k) (i j : ℕ)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => chebyshevTensorDerivativeSeries coeff u v i j x z)
      (chebyshevTensorDerivativeSeries coeff u v i (j+1) x y) y := by
  have hCoeff (k : ℕ × ℕ) : ‖(coeff ∘ Prod.swap) k‖ ≤ 4*M*q^(k.1+k.2) := by
    simpa only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap,Nat.add_comm] using hcoeff k.swap
  have h : HasDerivAt (fun z => chebyshevTensorDerivativeSeries (coeff ∘ Prod.swap) v u j i z x)
      (chebyshevTensorDerivativeSeries (coeff ∘ Prod.swap) v u (j+1) i y x) y :=
    hasDerivAt_chebyshevTensorSeries_left (coeff ∘ Prod.swap) hq₀ hq₁ hCoeff v u hv hu j i hy hx
  simpa only [chebyshevTensorDerivativeSeries_swap] using h

/-- On the open real square, the derivative series equals the mixed
partial derivative, with any independent Lobatto reindexings. -/
theorem iteratedDeriv_chebyshevTensorSeries_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (coeff : ℕ × ℕ → E) {q M : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hcoeff : ∀ k : ℕ × ℕ, ‖coeff k‖ ≤ 4*M*q^(k.1+k.2))
    (u v : ℕ → ℕ) (hu : ∀ k, u k ≤ k) (hv : ∀ k, v k ≤ k) (i j : ℕ)
    {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv j (fun z => iteratedDeriv i
      (fun w => chebyshevTensorDerivativeSeries coeff u v 0 0 w z) x) y =
      chebyshevTensorDerivativeSeries coeff u v i j x y := by
  let S := chebyshevTensorDerivativeSeries coeff u v
  have hLeft (i : ℕ) : ∀ a ∈ Ioo (-1 : ℝ) 1, ∀ b ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv i (fun w => S 0 0 w b) a = S i 0 a b := by
    induction i with
    | zero => simp [iteratedDeriv_zero]
    | succ i ih =>
      intro a ha b hb
      rw [iteratedDeriv_succ]
      have hEq : (fun w => iteratedDeriv i (fun z => S 0 0 z b) w) =ᶠ[𝓝 a] (fun w => S i 0 w b) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-1 : ℝ) 1,isOpen_Ioo.mem_nhds ha,fun w hw => ih w hw b hb⟩
      rw [hEq.deriv_eq]
      exact (hasDerivAt_chebyshevTensorSeries_left coeff hq₀ hq₁ hcoeff u v hu hv i 0 ha
        (abs_le.mpr ⟨hb.1.le,hb.2.le⟩)).deriv
  have hEq : (fun z => iteratedDeriv i (fun w => S 0 0 w z) x) =ᶠ[𝓝 y] (fun z => S i 0 x z) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-1 : ℝ) 1,isOpen_Ioo.mem_nhds hy,fun z hz => hLeft i x hx z hz⟩
  rw [hEq.iteratedDeriv_eq]
  change iteratedDeriv j (fun z => S i 0 x z) y = S i j x y
  clear hEq hLeft
  have hRight (j : ℕ) : ∀ z ∈ Ioo (-1 : ℝ) 1, iteratedDeriv j (fun t => S i 0 x t) z = S i j x z := by
    induction j with
    | zero => simp [iteratedDeriv_zero]
    | succ j ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hEq : (fun z => iteratedDeriv j (fun t => S i 0 x t) z) =ᶠ[𝓝 z] (fun z => S i j x z) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-1 : ℝ) 1,isOpen_Ioo.mem_nhds hz,ih⟩
      rw [hEq.deriv_eq]
      exact (hasDerivAt_chebyshevTensorSeries_right coeff hq₀ hq₁ hcoeff u v hu hv i j
        (abs_le.mpr ⟨hx.1.le,hx.2.le⟩) hz).deriv
  exact hRight j y hy

end DufetelleMath.Analysis
