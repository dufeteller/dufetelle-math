/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PeriodicMixedLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Joint continuity of smooth families' mixed spatial derivatives. -/

open Set MeasureTheory
open scoped ContDiff

namespace LSV

private abbrev Plane := ℝ × ℝ

/-- At each parameter the field is spatially smooth. Its mixed derivatives
through the specified order vary jointly continuously. -/
structure HigherSpatialJetContinuity {P : Type*} [TopologicalSpace P]
    (s : ℕ) (F : P → Plane → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (F p)
  continuous_mixed : ∀ m n, m + n ≤ s →
    Continuous (fun w : P × Plane => mixedPartial (m,n) (F w.1) w.2)

namespace HigherSpatialJetContinuity

variable {P : Type*} [TopologicalSpace P] {F G : P → Plane → ℝ} {s : ℕ}

theorem restrict {r : ℕ} (hF : HigherSpatialJetContinuity s F) (hr : r ≤ s) :
    HigherSpatialJetContinuity r F :=
  ⟨hF.smooth, fun m n h => hF.continuous_mixed m n (h.trans hr)⟩

theorem value (hF : HigherSpatialJetContinuity s F) : Continuous (Function.uncurry F) :=
  hF.continuous_mixed 0 0 (Nat.zero_le s)

theorem const (c : P → ℝ) (hc : Continuous c) :
    HigherSpatialJetContinuity s (fun p _ => c p) := by
  refine ⟨fun _ => contDiff_const, ?_⟩
  intro m n _
  have cy (d : ℝ) : partialY (fun _ : Plane => d) = 0 := by
    funext z
    exact (smooth_slice_derivative_y _ contDiff_const z.1 z.2).unique (hasDerivAt_const z.2 d)
  have cx (d : ℝ) : partialX (fun _ : Plane => d) = 0 := by
    funext z
    exact (smooth_slice_derivative_x _ contDiff_const z.1 z.2).unique (hasDerivAt_const z.1 d)
  have hy (d : ℝ) (k : ℕ) :
      repeatedPartialY (k + 1) (fun _ : Plane => d) = 0 := by
    induction k with
    | zero => exact cy d
    | succ k ih =>
      change partialY (repeatedPartialY (k + 1) (fun _ : Plane => d)) = 0
      rw [ih]
      exact cy 0
  have hx (d : ℝ) (k : ℕ) :
      repeatedPartialX (k + 1) (fun _ : Plane => d) = 0 := by
    induction k with
    | zero => exact cx d
    | succ k ih =>
      change partialX (repeatedPartialX (k + 1) (fun _ : Plane => d)) = 0
      rw [ih]
      exact cx 0
  have hx₀ (k : ℕ) : repeatedPartialX k (0 : Plane → ℝ) = 0 := by
    cases k with
    | zero => rfl
    | succ k => exact hx 0 k
  cases n with
  | zero =>
    cases m with
    | zero => exact hc.comp continuous_fst
    | succ m => simpa only [mixedPartial, repeatedPartialY, hx, Pi.zero_apply] using
        (continuous_const : Continuous (fun _ : P × Plane => (0 : ℝ)))
  | succ n => simpa only [mixedPartial, hy, hx₀, Pi.zero_apply] using
      (continuous_const : Continuous (fun _ : P × Plane => (0 : ℝ)))

theorem mul (hF : HigherSpatialJetContinuity s F) (hG : HigherSpatialJetContinuity s G) :
    HigherSpatialJetContinuity s (fun p z => F p z * G p z) := by
  refine ⟨fun p => (hF.smooth p).mul (hG.smooth p), ?_⟩
  intro m n h
  simp_rw [mixedPartial_product m n _ _ (hF.smooth _) (hG.smooth _)]
  refine continuous_finsetSum _ fun j hj => continuous_finsetSum _ fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  exact (continuous_const.mul (hF.continuous_mixed i j (by omega))).mul
    (hG.continuous_mixed (m - i) (n - j) (by omega))

theorem add (hF : HigherSpatialJetContinuity s F) (hG : HigherSpatialJetContinuity s G) :
    HigherSpatialJetContinuity s (fun p z => F p z + G p z) := by
  refine ⟨fun p => (hF.smooth p).add (hG.smooth p), ?_⟩
  intro m n h
  convert (hF.continuous_mixed m n h).add (hG.continuous_mixed m n h) using 1
  funext w
  have sx : ContDiff ℝ ∞ (fun x : ℝ => (x,w.2.2)) := contDiff_id.prodMk contDiff_const
  have y (p : P) : repeatedPartialY n (fun z => F p z + G p z) =
      fun z => repeatedPartialY n (F p) z + repeatedPartialY n (G p) z := by
    funext z
    have sc : ContDiff ℝ ∞ (fun y : ℝ => (z.1,y)) := contDiff_const.prodMk contDiff_id
    rw [repeatedPartialY_eq_iteratedDeriv_slice n _ ((hF.smooth p).add (hG.smooth p)),
      repeatedPartialY_eq_iteratedDeriv_slice n _ (hF.smooth p),
      repeatedPartialY_eq_iteratedDeriv_slice n _ (hG.smooth p)]
    exact iteratedDeriv_add
      (((hF.smooth p).comp sc |>.of_le (by simp)).contDiffAt)
      (((hG.smooth p).comp sc |>.of_le (by simp)).contDiffAt)
  let f := repeatedPartialY n (F w.1)
  let g := repeatedPartialY n (G w.1)
  have sf := repeatedPartialY_smooth n (F w.1) (hF.smooth w.1)
  have sg := repeatedPartialY_smooth n (G w.1) (hG.smooth w.1)
  change repeatedPartialX m (repeatedPartialY n (fun z => F w.1 z + G w.1 z)) w.2 =
    repeatedPartialX m f w.2 + repeatedPartialX m g w.2
  rw [y, repeatedPartialX_eq_iteratedDeriv_slice m _ (sf.add sg),
    repeatedPartialX_eq_iteratedDeriv_slice m f sf, repeatedPartialX_eq_iteratedDeriv_slice m g sg]
  exact iteratedDeriv_add (((sf.comp sx).of_le (by simp)).contDiffAt)
    (((sg.comp sx).of_le (by simp)).contDiffAt)

theorem pullback {Q : Type*} [TopologicalSpace Q] (hF : HigherSpatialJetContinuity s F)
    (f : Q → P) (hf : Continuous f) : HigherSpatialJetContinuity s (fun q => F (f q)) :=
  ⟨fun q => hF.smooth (f q), fun m n h =>
    (hF.continuous_mixed m n h).comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩

private theorem price_shift (m n : ℕ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    mixedPartial (m,n) (partialX f) = mixedPartial (m + 1,n) f := by
  have moveY (k : ℕ) : repeatedPartialY k (partialX f) = partialX (repeatedPartialY k f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [repeatedPartialY, ih, repeatedPartialY,
        smooth_partialX_partialY_commute _ (repeatedPartialY_smooth k f hf)]
  have moveX (k : ℕ) (g : Plane → ℝ) :
      repeatedPartialX k (partialX g) = repeatedPartialX (k + 1) g := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change partialX (repeatedPartialX k (partialX g)) =
        partialX (repeatedPartialX (k + 1) g)
      rw [ih]
  exact (congrArg (repeatedPartialX m) (moveY n)).trans (moveX m (repeatedPartialY n f))

private theorem factor_shift (m n : ℕ) (f : Plane → ℝ) :
    mixedPartial (m,n) (partialY f) = mixedPartial (m,n + 1) f := by
  have moveY (k : ℕ) : repeatedPartialY k (partialY f) = repeatedPartialY (k + 1) f := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change partialY (repeatedPartialY k (partialY f)) =
        partialY (repeatedPartialY (k + 1) f)
      rw [ih]
  exact congrArg (repeatedPartialX m) (moveY n)

/-- Scalar composition preserves joint mixed-jet continuity if the outer
function is smooth on an open set containing all values of the family. -/
theorem comp_scalar {g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hg : ContDiffOn ℝ ∞ g S) (hF : HigherSpatialJetContinuity s F)
    (hFS : ∀ p z, F p z ∈ S) : HigherSpatialJetContinuity s (fun p z => g (F p z)) := by
  induction s generalizing F g with
  | zero =>
    refine ⟨fun p => hg.comp_contDiff (hF.smooth p) (hFS p), ?_⟩
    intro m n hm
    have hm₀ : m = 0 := by omega
    have hn₀ : n = 0 := by omega
    subst m n
    exact hg.continuousOn.comp_continuous hF.value (fun w => hFS w.1 w.2)
  | succ s ih =>
    have hdg : ContDiffOn ℝ ∞ (deriv g) S := hg.deriv_of_isOpen hS (by simp)
    have houter := ih hdg (hF.restrict (Nat.le_succ s)) hFS
    have hs (p : P) : ContDiff ℝ ∞ (fun z => g (F p z)) :=
      hg.comp_contDiff (hF.smooth p) (hFS p)
    have hdx : HigherSpatialJetContinuity s (fun p => partialX (F p)) :=
      ⟨fun p => smooth_partialX _ (hF.smooth p), fun m n hm => by
        simpa only [price_shift m n (hF.smooth _)] using hF.continuous_mixed (m + 1) n (by omega)⟩
    have hdy : HigherSpatialJetContinuity s (fun p => partialY (F p)) :=
      ⟨fun p => smooth_partialY _ (hF.smooth p), fun m n hm => by
        simpa only [factor_shift] using hF.continuous_mixed m (n + 1) (by omega)⟩
    have hchain (p : P) (z : Plane) :
        HasDerivAt g (deriv g (F p z)) (F p z) :=
      ((hg.differentiableOn (by simp) (F p z) (hFS p z)).differentiableAt
        (hS.mem_nhds (hFS p z))).hasDerivAt
    have ex (p : P) : partialX (fun z => g (F p z)) =
        fun z => deriv g (F p z) * partialX (F p) z := by
      funext z
      exact (smooth_slice_derivative_x _ (hs p) z.1 z.2).unique
        ((hchain p z).comp z.1 (smooth_slice_derivative_x _ (hF.smooth p) z.1 z.2))
    have ey (p : P) : partialY (fun z => g (F p z)) =
        fun z => deriv g (F p z) * partialY (F p) z := by
      funext z
      exact (smooth_slice_derivative_y _ (hs p) z.1 z.2).unique
        ((hchain p z).comp z.2 (smooth_slice_derivative_y _ (hF.smooth p) z.1 z.2))
    refine ⟨hs, ?_⟩
    intro m n h
    cases m with
    | zero =>
      cases n with
      | zero => exact hg.continuousOn.comp_continuous hF.value (fun w => hFS w.1 w.2)
      | succ n =>
        convert (houter.mul hdy).continuous_mixed 0 n (by omega) using 1
        funext w
        rw [← ey, factor_shift]
    | succ m =>
      convert (houter.mul hdx).continuous_mixed m n (by omega) using 1
      funext w
      rw [← ex, price_shift m n (hs w.1)]

/-- Division preserves the joint continuity of the mixed spatial jets
where the denominator is nonzero. -/
theorem div (hF : HigherSpatialJetContinuity s F) (hG : HigherSpatialJetContinuity s G)
    (hn : ∀ p z, G p z ≠ 0) : HigherSpatialJetContinuity s (fun p z => F p z / G p z) := by
  have hi (p : P) (z : Plane) : G p z ∈ ({0} : Set ℝ)ᶜ := hn p z
  simpa only [div_eq_mul_inv] using hF.mul (comp_scalar isClosed_singleton.isOpen_compl (contDiffOn_inv ℝ) hG hi)

theorem sqrt (hF : HigherSpatialJetContinuity s F) (hp : ∀ p z, 0 < F p z) :
    HigherSpatialJetContinuity s (fun p z => Real.sqrt (F p z)) := by
  have hs : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) :=
    fun _ hx => (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  exact comp_scalar isOpen_Ioi hs hF hp


/-- A price derivative has jointly continuous jets one order lower. -/
theorem derivative_x (hF : HigherSpatialJetContinuity (s + 1) F) :
    HigherSpatialJetContinuity s (fun p => LSV.partialX (F p)) :=
  ⟨fun p => smooth_partialX _ (hF.smooth p), fun m n hm => by
    simpa only [price_shift m n (hF.smooth _)] using hF.continuous_mixed (m + 1) n (by omega)⟩

/-- A factor derivative has jointly continuous jets one order lower. -/
theorem derivative_y (hF : HigherSpatialJetContinuity (s + 1) F) :
    HigherSpatialJetContinuity s (fun p => LSV.partialY (F p)) :=
  ⟨fun p => smooth_partialY _ (hF.smooth p), fun m n hm => by
    simpa only [factor_shift] using hF.continuous_mixed m (n + 1) (by omega)⟩

end HigherSpatialJetContinuity

/-- Fibre integration preserves joint continuity of all the spatial jets
through the given order. Factor derivatives of the result vanish. -/
theorem HigherSpatialJetContinuity.marginal {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] {s : ℕ} {F : P → Plane → ℝ}
    (hF : HigherSpatialJetContinuity s F) (L : ℝ) :
    HigherSpatialJetContinuity s (fun p => liftX (marginal L (F p))) := by
  refine ⟨fun p => (smooth_marginal L _ (hF.smooth p)).comp contDiff_fst, ?_⟩
  intro m n h
  simp_rw [mixedPartial_marginal L m n (hF.smooth _)]
  cases n with
  | zero =>
    simp only [ite_true]
    apply continuous_parametric_integral_of_continuous (μ := volume) (s := Icc 0 L) _ isCompact_Icc
    exact (hF.continuous_mixed m 0 h).comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))
  | succ n => simp only [Nat.succ_ne_zero, ite_false, Pi.zero_apply, continuous_const]

end LSV
