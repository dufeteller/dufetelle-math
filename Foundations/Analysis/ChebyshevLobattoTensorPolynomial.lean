/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevTensorReconstruction

/-! The finite Chebyshev–Lobatto tensor interpolant and its grouped coefficients. -/

open Set Polynomial Polynomial.Chebyshev

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The coefficient of a tensor mode is the sum of all coefficients folding to it. -/
noncomputable def chebyshevLobattoTensorAliasedCoeff
    {E : Type*} [NormedAddCommGroup E] (p : ℕ) (coeff : ℕ × ℕ → E)
    (r : Fin (p+1) × Fin (p+1)) : E :=
  ∑' k : ℕ × ℕ, if chebyshevLobattoFold p k.1 = r.1.val ∧ chebyshevLobattoFold p k.2 = r.2.val
    then coeff k else 0

/-- The reindexed infinite series is the finite tensor polynomial with the
exact grouped alias coefficients. This identity applies to every mixed order. -/
theorem chebyshevLobattoTensorSeries_eq_polynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ) (coeff : ℕ × ℕ → E) (hcoeff : Summable (fun k => ‖coeff k‖))
    (i j : ℕ) (x y : ℝ) :
    chebyshevTensorDerivativeSeries coeff (chebyshevLobattoFold p) (chebyshevLobattoFold p) i j x y =
      ∑ r : Fin (p+1) × Fin (p+1), (chebyshevDerivativeMode i r.1.val x*
        chebyshevDerivativeMode j r.2.val y) • chebyshevLobattoTensorAliasedCoeff p coeff r := by
  let fold (k : ℕ × ℕ) : Fin (p+1) × Fin (p+1) :=
    (⟨chebyshevLobattoFold p k.1,Nat.lt_succ_of_le (chebyshevLobattoFold_le p k.1).1⟩,
     ⟨chebyshevLobattoFold p k.2,Nat.lt_succ_of_le (chebyshevLobattoFold_le p k.2).1⟩)
  let G (r : Fin (p+1) × Fin (p+1)) (k : ℕ × ℕ) := if fold k = r then coeff k else 0
  let W (r : Fin (p+1) × Fin (p+1)) := chebyshevDerivativeMode i r.1.val x*chebyshevDerivativeMode j r.2.val y
  have hG (r : Fin (p+1) × Fin (p+1)) : Summable (G r) :=
    Summable.of_norm_bounded hcoeff (fun k => by by_cases hk : fold k = r <;> simp [G,hk])
  have hGroups (r : Fin (p+1) × Fin (p+1)) : (∑' k, G r k) = chebyshevLobattoTensorAliasedCoeff p coeff r := by
    apply tsum_congr
    intro k
    have he : fold k = r ↔ chebyshevLobattoFold p k.1 = r.1.val ∧ chebyshevLobattoFold p k.2 = r.2.val := by
      constructor
      · intro h
        exact ⟨congrArg (fun a : Fin (p+1) × Fin (p+1) => a.1.val) h,
          congrArg (fun a : Fin (p+1) × Fin (p+1) => a.2.val) h⟩
      · intro h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    simp only [G,he,chebyshevLobattoTensorAliasedCoeff]
  have hExact (k : ℕ × ℕ) : W (fold k) • coeff k = ∑ r : Fin (p+1) × Fin (p+1), W r • G r k := by
    rw [Finset.sum_eq_single (fold k)]
    · simp [G]
    · intro r _ hr
      simp [G,Ne.symm hr]
    · simp
  calc
    _ = ∑' k, W (fold k) • coeff k := rfl
    _ = ∑' k, ∑ r : Fin (p+1) × Fin (p+1), W r • G r k := tsum_congr hExact
    _ = ∑ r : Fin (p+1) × Fin (p+1), ∑' k, W r • G r k :=
      Summable.tsum_finsetSum (fun r _ => (hG r).const_smul _)
    _ = _ := Finset.sum_congr rfl fun r _ => ((hG r).tsum_const_smul _).trans (congrArg (W r • ·) (hGroups r))

/-- A tensor grid sample agrees exactly with its folded series. -/
theorem chebyshevLobattoTensorSeries_at_nodes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : ℕ × ℕ → E) {p : ℕ} (hp : 0 < p) (j l : ℕ) :
    let x := Real.cos (j*Real.pi/p)
    let y := Real.cos (l*Real.pi/p)
    chebyshevTensorDerivativeSeries coeff id id 0 0 x y =
      chebyshevTensorDerivativeSeries coeff (chebyshevLobattoFold p) (chebyshevLobattoFold p) 0 0 x y := by
  intro x y
  apply tsum_congr
  intro k
  simp only [chebyshevDerivativeMode,id_eq,Function.iterate_zero]
  rw [chebyshevLobatto_eval_fold hp j k.1,chebyshevLobatto_eval_fold hp l k.2]

end DufetelleMath.Analysis
