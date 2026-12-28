/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Product increments over a finite time subdivision. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The two left-weighted increment sums plus their mixed correction
are the terminal product minus its initial value. -/
theorem sum_discreteProduct_increments {R : Type*} [CommRing R] (a b : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k*(b (k+1)-b k))+
      (∑ k ∈ Finset.range n, b k*(a (k+1)-a k))+
      (∑ k ∈ Finset.range n, (a (k+1)-a k)*(b (k+1)-b k)) = a n*b n-a 0*b 0 := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_range_sub (fun k => a k*b k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end DufetelleMath.Analysis
