/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevLobattoTensorDerivatives

/-! Read mixed Chebyshev derivatives in the physical coordinates of an affine square. -/

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

/-- On an affine square the mixed termwise derivative acquires the powers
of the affine slopes in the two coordinates. -/
theorem iteratedDeriv_chebyshevTensorSeries_affine_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (coeff : ℕ × ℕ → E) {q M : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hcoeff : ∀ k : ℕ × ℕ, ‖coeff k‖ ≤ 4*M*q^(k.1+k.2))
    (u v : ℕ → ℕ) (hu : ∀ k, u k ≤ k) (hv : ∀ k, v k ≤ k) (i j : ℕ)
    (c d x₀ y₀ : ℝ) {x y : ℝ}
    (hx : c*x+x₀ ∈ Ioo (-1 : ℝ) 1) (hy : d*y+y₀ ∈ Ioo (-1 : ℝ) 1) :
    let S := chebyshevTensorDerivativeSeries coeff u v
    iteratedDeriv j (fun z => iteratedDeriv i (fun w => S 0 0 (c*w+x₀) (d*z+y₀)) x) y =
      (c^i*d^j) • S i j (c*x+x₀) (d*y+y₀) := by
  intro S
  let X (z : ℝ) := c*z+x₀
  let Y (z : ℝ) := d*z+y₀
  have hX (z : ℝ) : HasDerivAt X c z := by
    exact (hasDerivAt_const_mul (x := z) c).add_const x₀
  have hY (z : ℝ) : HasDerivAt Y d z := by
    exact (hasDerivAt_const_mul (x := z) d).add_const y₀
  have hXopen (z : ℝ) (hz : X z ∈ Ioo (-1 : ℝ) 1) : ∀ᶠ w in 𝓝 z, X w ∈ Ioo (-1 : ℝ) 1 :=
    (hX z).continuousAt (isOpen_Ioo.mem_nhds hz)
  have hYopen (z : ℝ) (hz : Y z ∈ Ioo (-1 : ℝ) 1) : ∀ᶠ w in 𝓝 z, Y w ∈ Ioo (-1 : ℝ) 1 :=
    (hY z).continuousAt (isOpen_Ioo.mem_nhds hz)
  have hLeft (i : ℕ) : ∀ a b, X a ∈ Ioo (-1 : ℝ) 1 → Y b ∈ Ioo (-1 : ℝ) 1 →
      iteratedDeriv i (fun w => S 0 0 (X w) (Y b)) a = c^i • S i 0 (X a) (Y b) := by
    induction i with
    | zero => simp [iteratedDeriv_zero]
    | succ i ih =>
      intro a b ha hb
      rw [iteratedDeriv_succ]
      have he : (fun w => iteratedDeriv i (fun z => S 0 0 (X z) (Y b)) w) =ᶠ[𝓝 a]
          (fun w => c^i • S i 0 (X w) (Y b)) :=
        (hXopen a ha).mono fun w hw => ih w b hw hb
      rw [he.deriv_eq]
      have h := hasDerivAt_chebyshevTensorSeries_left coeff hq₀ hq₁ hcoeff u v hu hv i 0 ha
        (abs_le.mpr ⟨hb.1.le,hb.2.le⟩)
      have h' : HasDerivAt (fun w => c^i • S i 0 (X w) (Y b))
          ((c^i*c) • S (i+1) 0 (X a) (Y b)) a := by
        have hFun : ((c^i) • (fun w => S i 0 (X w) (Y b))) =
            (fun w => c^i • S i 0 (X w) (Y b)) := funext fun _ => rfl
        rw [← hFun]
        simpa only [S,chebyshevTensorDerivativeSeries,Function.comp_def,smul_smul] using
          (h.scomp a (hX a)).const_smul (c^i)
      simpa only [pow_succ] using h'.deriv
  have he : (fun z => iteratedDeriv i (fun w => S 0 0 (X w) (Y z)) x) =ᶠ[𝓝 y]
      (fun z => c^i • S i 0 (X x) (Y z)) :=
    (hYopen y hy).mono fun z hz => hLeft i x z hx hz
  rw [he.iteratedDeriv_eq]
  have hRight (j : ℕ) : ∀ b, Y b ∈ Ioo (-1 : ℝ) 1 →
      iteratedDeriv j (fun z => c^i • S i 0 (X x) (Y z)) b = (c^i*d^j) • S i j (X x) (Y b) := by
    induction j with
    | zero => simp [iteratedDeriv_zero]
    | succ j ih =>
      intro b hb
      rw [iteratedDeriv_succ]
      have he' : (fun z => iteratedDeriv j (fun w => c^i • S i 0 (X x) (Y w)) z) =ᶠ[𝓝 b]
          (fun z => (c^i*d^j) • S i j (X x) (Y z)) :=
        (hYopen b hb).mono fun w hw => ih w hw
      rw [he'.deriv_eq]
      have h := hasDerivAt_chebyshevTensorSeries_right coeff hq₀ hq₁ hcoeff u v hu hv i j
        (abs_le.mpr ⟨hx.1.le,hx.2.le⟩) hb
      have h' : HasDerivAt (fun z => (c^i*d^j) • S i j (X x) (Y z))
          ((c^i*d^j*d) • S i (j+1) (X x) (Y b)) b := by
        have hFun : ((c^i*d^j) • (fun z => S i j (X x) (Y z))) =
            (fun z => (c^i*d^j) • S i j (X x) (Y z)) := funext fun _ => rfl
        rw [← hFun]
        simpa only [S,X,Function.comp_def,smul_smul] using
          (h.scomp b (hY b)).const_smul (c^i*d^j)
      simpa only [pow_succ,mul_assoc] using h'.deriv
  exact hRight j y hy

end DufetelleMath.Analysis
