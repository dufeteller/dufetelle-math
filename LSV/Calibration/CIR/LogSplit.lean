/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogLevels

/-!
# A dyadic criterion for approximation of log densities in the dynamic estimate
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


def Resolved (μ : Measure (ℝ × ℝ)) (U : Set (ℝ × ℝ)) (P ε K l : ℝ)
    (F B : ℝ × ℝ → ℝ) :=
  (∀ z ∈ U, ContDiffAt ℝ ∞ B z ∧ |F z-B z| ≤ 2*l) ∧
  Budget μ (fun z => (|time B z|/l^(-1-ε))^P) K ∧
  Budget μ (fun z => (|price (F-B) z|/1)^P) K

theorem dyadic {ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε) (hk : 0 ≤ K) :
    ∃ B ≥ (2:ℝ), ∀ {μ : Measure (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
      {F : ℝ × ℝ → ℝ} {H D : ℕ → ℝ × ℝ → ℝ} {l : ℝ} {N : ℕ},
      (∀ᵐ z ∂μ, z ∈ U) → l ∈ Ioc (0:ℝ) 1 → N ≠ 0 → 4*P ≤ N →
      Levels U F H D l → Moments μ N K D → Resolved μ U P ε B l F (blend l H) := by
  obtain ⟨C,hc,hC⟩ := correction_bound
  let A := (2+66*C)^P*(3*K)
  refine ⟨max 2 A,le_max_left _ _,?_⟩
  intro μ U F H D l N hu hl hn hp G W
  have hh : ∀ᵐ z ∂μ, l*|time (blend l H) z| ≤ (1+66*C)*envelope N D z^4 ∧
      |price (F-blend l H) z| ≤ (2+66*C)*envelope N D z^4 := by
    filter_upwards [hu] with z hz
    obtain ⟨h1,_,he⟩ := envelope_bound hn (G.finite hz)
    exact G.derivatives hz hl.1 hc hC h1 he
  have hL : 0 < l^(-1-ε) := Real.rpow_pos_of_pos hl.1 _
  have hx : l⁻¹ ≤ l^(-1-ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2 (by linarith)
  have hc' : 0 ≤ 2+66*C := by linarith
  refine ⟨fun z hz => ⟨blend_smooth hl.1 (G.local_control hz) (G.regular z hz),
    G.residual hz hl.1⟩,?_,?_⟩
  · have h := W.test hk hn hP hp hc' hL (f := time (blend l H)) (meas_part _ _) (by
      filter_upwards [hh] with z hz
      apply (div_le_div_of_nonneg_left (abs_nonneg _) (inv_pos.mpr hl.1) hx).trans
      rw [div_inv_eq_mul,mul_comm]
      exact hz.1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    exact ⟨h.integrable,h.upper.trans (le_max_right _ _)⟩
  have h := W.test hk hn hP hp hc' one_pos (f := price (F-blend l H)) (meas_part _ _)
    (hh.mono fun z hz => by rw [div_one]; exact hz.2)
  exact ⟨h.integrable,h.upper.trans (le_max_right _ _)⟩

theorem split {p w ξ : ℝ} (T : Dynamic.Tuning p w ξ) (hk : 0 ≤ K) :
    ∃ B ≥ (2:ℝ), ∀ {μ : Measure (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
      {F : ℝ × ℝ → ℝ} {H D : ℕ → ℝ × ℝ → ℝ} {l : ℝ} {N : ℕ},
      (∀ᵐ z ∂μ, z ∈ U) → l ∈ Ioc (0:ℝ) 1 → N ≠ 0 → 4*T.P ≤ N →
      Levels U F H D l → Moments μ N K D →
      T.Split μ B l (time (blend l H)) (price (F-blend l H)) (F-blend l H) := by
  obtain ⟨B,hB,hh⟩ := dyadic (show 0 ≤ T.P by linarith [T.large]) T.small.1.le hk
  refine ⟨B,hB,?_⟩
  intro μ U F H D l N hu hl hn hp G W
  obtain ⟨hh,h1,h2⟩ := hh hu hl hn hp G W
  exact ⟨h1,h2,hu.mono fun z hz => (hh z hz).2.trans (mul_le_mul_of_nonneg_right hB hl.1.le)⟩

end LogApprox
end
end LSV.Calibration.CIR
