/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorProbe
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Removal of the price cutoff in a one-sided CIR generator bound. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem factorProbe_bound {d x v p r q u w g b M N K L : ℝ}
    (hd : 0 ≤ d) (hx : |x| ≤ M) (hv : |v| ≤ N) (hp : |p| ≤ K)
    (hr : |r| ≤ K) (hq : |q| ≤ L) (hu : |u| ≤ L) (hw : w ≤ b)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hb : 0 ≤ b) :
    x*((r-p)*q) + v*(p*u) + d*g*w ≤ d*b + (M*2*L + N*L)*K := by
  have hm := (abs_nonneg x).trans hx
  have hn := (abs_nonneg v).trans hv
  have hk := (abs_nonneg p).trans hp
  have h₁ : x*((r-p)*q) ≤ M*((K+K)*L) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul hx (mul_le_mul ((abs_sub _ _).trans (add_le_add hr hp))
      hq (abs_nonneg _) (by positivity)) (by positivity) hm
  have h₂ : v*(p*u) ≤ N*(K*L) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul hv (mul_le_mul hp hu (abs_nonneg _) hk) (by positivity) hn
  have h₃ : d*g*w ≤ d*b :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg hd hg) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd hg') hb)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans (by ring_nf; exact le_rfl)

/-- Every scalar upper bound survives on the joint state space up to an
error tending to zero. The same compact tests work at every time. -/
theorem exists_cirFactorProbes (ν rate ξ : ℝ) {A C : ℝ → ℝ → ℝ}
    {M N b : ℝ} (ha : ∀ t x, |A t x| ≤ M) (hc : ∀ t x, |C t x| ≤ N)
    (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hG : ∀ y, 0 ≤ y → (ν-rate*y)*deriv f y + y*deriv (deriv f) y ≤ b) :
    ∃ (v : ℕ → ℝ × ℝ → ℝ) (L : ℝ), 0 ≤ L ∧ (∀ n, IsCIRGeneratorTest (v n)) ∧
      (∀ n z, |v n z| ≤ |f z.2|) ∧ (∀ z, ∀ᶠ n in atTop, v n z = f z.2) ∧
      ∀ n t z, 0 ≤ z.2 → cirPhysicalSpatialGenerator ν rate ξ (A t) (C t) (v n) z ≤
        ξ^2/2*b + L/((n:ℝ)+1) := by
  obtain ⟨g,D,hD,hg,hbnd,hlim⟩ := exists_cirPricePlateaus
  obtain ⟨K,hK⟩ := (cf.mul_left (f := id)).exists_bound_of_continuous (continuous_id.mul hf.continuous)
  have hdf := (contDiff_infty_iff_deriv.mp hf).2.continuous
  obtain ⟨J,hJ⟩ := (cf.deriv.mul_left (f := id)).exists_bound_of_continuous (continuous_id.mul hdf)
  let L := max K J
  let B := |rate/ν| * (M/2)
  have hM := (abs_nonneg _).trans (ha 0 0)
  have hN := (abs_nonneg _).trans (hc 0 0)
  have hL : 0 ≤ L := (norm_nonneg _).trans ((hK 0).trans (le_max_left _ _))
  have hB : 0 ≤ B := by unfold B; positivity
  let v (n : ℕ) (z : ℝ × ℝ) := g n z.1 * f z.2
  have hp (n : ℕ) := cirFactorProbe (hg n).1 (hg n).2 hf cf
  refine ⟨v,(B*2*L + N*L)*D,by positivity,fun n => (hp n).1,?_,?_,?_⟩
  · intro n z
    unfold v
    rw [abs_mul, abs_of_nonneg (hbnd n z.1).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbnd n z.1).2.1
  · intro z
    exact (hlim z.1).mono fun n hn => by simp only [v, hn, one_mul]
  · intro n t z hz
    have hA : |rate/ν * (A t z.1/2)| ≤ B := by
      rw [abs_mul, abs_div (A t z.1) 2, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (ha t _) (by norm_num))
        (abs_nonneg _)
    have hq : |z.2 * f z.2| ≤ L := (show |z.2 * f z.2| ≤ K from by
      simpa only [Real.norm_eq_abs, Pi.mul_apply, id_eq] using hK z.2).trans
      (le_max_left _ _)
    have hu : |z.2 * deriv f z.2| ≤ L := (show |z.2 * deriv f z.2| ≤ J from by
      simpa only [Real.norm_eq_abs, Pi.mul_apply, id_eq] using hJ z.2).trans
      (le_max_right _ _)
    obtain ⟨hg₀,hg₁,hg₂,hg₃⟩ := hbnd n z.1
    change cirPhysicalSpatialGenerator ν rate ξ (A t) (C t) (fun z => g n z.1 * f z.2) z ≤ _
    rw [(hp n).2, mul_div_assoc _ D]
    exact factorProbe_bound (by positivity) hA (hc t _) hg₂ hg₃ hq hu (hG _ hz) hg₀ hg₁ hb

end DufetelleMath.MathematicalFinance
