/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevLobattoTensorDerivativeTail
import Foundations.Analysis.ChebyshevLobattoTensorGeometricTail
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Spatial derivatives of absolutely convergent Chebyshev tensor series. -/

open Polynomial Polynomial.Chebyshev Set

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.Analysis

/-- The derivative of the order-`i` mode is the order-`i+1` mode. -/
theorem hasDerivAt_chebyshevDerivativeMode (i k : ℕ) (x : ℝ) :
    HasDerivAt (fun z => chebyshevDerivativeMode i k z) (chebyshevDerivativeMode (i+1) k x) x := by
  simpa only [chebyshevDerivativeMode,Function.iterate_succ_apply'] using
    (derivative^[i] (T ℝ (k : ℤ))).hasDerivAt x

/-- Reading or folding a mode through a smaller index preserves the
summable derivative majorant at every point of the real square. -/
theorem norm_chebyshevDerivativeTensorTerm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : ℕ × ℕ → E) {q M : ℝ} (hcoeff : ∀ k : ℕ × ℕ, ‖coeff k‖ ≤ 4*M*q^(k.1+k.2))
    (i j : ℕ) (k : ℕ × ℕ) {u v : ℕ} (hu : u ≤ k.1) (hv : v ≤ k.2)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖(chebyshevDerivativeMode i u x*chebyshevDerivativeMode j v y) • coeff k‖ ≤
      4*M*(chebyshevDerivativeMajorant i q k.1*chebyshevDerivativeMajorant j q k.2) := by
  refine (norm_chebyshevDerivativeMode_mul_smul_le coeff hcoeff i j k hu hv hx hy).trans_eq ?_
  simp only [chebyshevDerivativeMajorant,pow_add]
  ring

private theorem summable_chebyshevTensorMajorant (i j : ℕ) {q M : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (fun k : ℕ × ℕ => 4*M*(chebyshevDerivativeMajorant i q k.1*chebyshevDerivativeMajorant j q k.2)) := by
  have hQ : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq₀]
  have h (r : ℕ) : Summable (chebyshevDerivativeMajorant r q) :=
    summable_pow_mul_geometric_of_norm_lt_one _ hQ
  exact ((h i).mul_of_nonneg (h j) (fun _ => by unfold chebyshevDerivativeMajorant; positivity)
    (fun _ => by unfold chebyshevDerivativeMajorant; positivity)).mul_left _

/-- The first coordinate derivative can be taken term by term on the open
square, for both the original and the reindexed Lobatto series. -/
theorem hasDerivAt_chebyshevTensorSeries_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (coeff : ℕ × ℕ → E) {q M : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hcoeff : ∀ k : ℕ × ℕ, ‖coeff k‖ ≤ 4*M*q^(k.1+k.2))
    (u v : ℕ → ℕ) (hu : ∀ k, u k ≤ k) (hv : ∀ k, v k ≤ k) (i j : ℕ)
    {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : |y| ≤ 1) :
    HasDerivAt (fun z => ∑' k : ℕ × ℕ,
      (chebyshevDerivativeMode i (u k.1) z*chebyshevDerivativeMode j (v k.2) y) • coeff k)
      (∑' k : ℕ × ℕ,
        (chebyshevDerivativeMode (i+1) (u k.1) x*chebyshevDerivativeMode j (v k.2) y) • coeff k) x := by
  let F (k : ℕ × ℕ) (z : ℝ) :=
    (chebyshevDerivativeMode i (u k.1) z*chebyshevDerivativeMode j (v k.2) y) • coeff k
  let G (k : ℕ × ℕ) (z : ℝ) :=
    (chebyshevDerivativeMode (i+1) (u k.1) z*chebyshevDerivativeMode j (v k.2) y) • coeff k
  have hD (k : ℕ × ℕ) (z : ℝ) : HasDerivAt (F k) (G k z) z :=
    ((hasDerivAt_chebyshevDerivativeMode i (u k.1) z).mul_const _).smul_const _
  have hSummable : Summable (fun k => F k 0) := Summable.of_norm_bounded
    (summable_chebyshevTensorMajorant (M := M) i j hq₀ hq₁) (fun k =>
      norm_chebyshevDerivativeTensorTerm_le coeff hcoeff i j k (hu _) (hv _) (by norm_num) hy)
  exact hasDerivAt_tsum_of_isPreconnected
    (summable_chebyshevTensorMajorant (M := M) (i+1) j hq₀ hq₁) isOpen_Ioo
    (convex_Ioo (-1 : ℝ) 1).isPreconnected (fun k z _ => hD k z)
    (fun k z hz => norm_chebyshevDerivativeTensorTerm_le coeff hcoeff (i+1) j k (hu _) (hv _)
      (abs_le.mpr ⟨hz.1.le,hz.2.le⟩) hy) (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num) hSummable hx

end DufetelleMath.Analysis
