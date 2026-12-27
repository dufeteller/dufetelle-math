/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogPower

/-!
# Spatial and temporal derivatives on the active dyadic levels
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {μ : Measure (ℝ × ℝ)} {U : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
  {H D : ℕ → ℝ × ℝ → ℝ} {z : ℝ × ℝ}


def time (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ F z (1,0)
def price (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ F z (0,1)

theorem meas_part (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : Measurable (fun z => fderiv ℝ F z w) := by
  have hc : Continuous (fun f : ℝ × ℝ →L[ℝ] ℝ => f w) := continuous_id.clm_apply continuous_const
  exact hc.measurable.comp (measurable_fderiv ℝ F)

theorem ht (h : ContDiffAt ℝ ∞ F z) : HasDerivAt (fun t => F (t,z.2)) (time F z) z.1 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem hx (h : ContDiffAt ℝ ∞ F z) : HasDerivAt (fun x => F (z.1,x)) (price F z) z.2 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))

/-- Per-radius estimates. D controls the score, the scaled derivatives and
the large increments, with no derivative of D needed. -/
structure Levels (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (H D : ℕ → ℝ × ℝ → ℝ) (l : ℝ) : Prop where
  smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ F z
  regular : ∀ z ∈ U, ∀ n, ContDiffAt ℝ ∞ (H n) z
  limit : ∀ z ∈ U, Tendsto (fun n => H n z) atTop (𝓝 (F z))
  bounded : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, w ∈ U ∧ ∀ n, D n w ∈ Icc 0 M
  score : ∀ z ∈ U, |price F z| ≤ D 0 z
  space : ∀ z ∈ U, ∀ n, |price (H n) z| ≤ D n z
  clock : ∀ z ∈ U, ∀ n, scale l n * |time (H n) z| ≤ D n z
  large : ∀ z ∈ U, ∀ n, active l H n z → 1 ≤ radius n^3 * D n z

namespace Levels
variable (G : Levels U F H D l)
include G

theorem finite (hz : z ∈ U) : ∃ M, ∀ n, D n z ∈ Icc 0 M := by
  obtain ⟨M,hm⟩ := G.bounded z hz
  exact ⟨M,hm.self_of_nhds.2⟩

theorem signal (hz : z ∈ U) (hd : ∀ n, radius n*D n z ≤ Z) : rare l H z Z := by
  intro n hn
  apply (G.large z hz n hn).trans
  rw [show radius n^3 * D n z = radius n^2 * (radius n*D n z) by ring]
  exact mul_le_mul_of_nonneg_left (hd _) (sq_nonneg _)

theorem local_control (hz : z ∈ U) : Local l H z := by
  obtain ⟨M,hm⟩ := G.bounded z hz
  refine ⟨M,hm.mono fun w hw => G.signal hw.1 fun n => ?_⟩
  exact (mul_le_of_le_one_left (hw.2 n).1 (radius_le _)).trans (hw.2 n).2

theorem residual (hz : z ∈ U) (hl : 0 < l) : |F z - blend l H z| ≤ 2*l := by
  obtain ⟨M,hm⟩ := G.local_control hz
  exact blend_error hl hm.self_of_nhds (G.limit z hz)

theorem derivatives (hz : z ∈ U) (hl : 0 < l) (hc : 1 ≤ C)
    (hC : ∀ r > (0:ℝ), ∀ x, |deriv (correct r) x| ≤ C)
    (hZ : 1 ≤ Z) (hd : ∀ n, radius n*D n z ≤ Z) :
    l*|time (blend l H) z| ≤ (1+66*C)*Z^4 ∧
    |price (F-blend l H) z| ≤ (2+66*C)*Z^4 := by
  have hr := G.local_control hz
  have hh := blend_smooth hl hr (G.regular z hz)
  constructor
  · rw [← (ht hh).deriv]
    apply rate (γ := fun t => (t,z.2)) (H := H) (by fun_prop) hl hl hZ hc hC hr
      ⟨G.signal hz hd,?_⟩ (fun n => ht (G.regular z hz n))
    intro n
    exact le_trans (by unfold scale; exact le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left (G.clock z hz n) (radius_pos n).le).trans (hd n))
  have hp : |price (blend l H) z| ≤ (1+66*C)*Z^4 := by
    rw [← (hx hh).deriv,← one_mul |deriv _ _|]
    apply rate (γ := fun x => (z.1,x)) (H := H) (by fun_prop) hl one_pos hZ hc hC hr
      ⟨G.signal hz hd,?_⟩ (fun n => hx (G.regular z hz n))
    intro n
    rw [one_mul]
    have hu : radius n^5 ≤ radius n := by
      simpa using pow_le_pow_of_le_one (radius_pos n).le (radius_le n) (by decide : 1 ≤ (5:ℕ))
    exact (mul_le_mul hu (G.space z hz n) (abs_nonneg _) (radius_pos _).le).trans (hd _)
  have he : price (F-blend l H) z = price F z-price (blend l H) z := by
    unfold price
    rw [fderiv_sub ((G.smooth z hz).differentiableAt (by simp)) (hh.differentiableAt (by simp))]
    rfl
  have hu : D 0 z ≤ Z := by simpa [radius] using hd 0
  rw [he]
  apply (abs_sub _ _).trans
  linarith only [hp,G.score z hz,hu,le_self_pow₀ hZ (by decide : (4:ℕ) ≠ 0)]

end Levels

end LogApprox
end
end LSV.Calibration.CIR
