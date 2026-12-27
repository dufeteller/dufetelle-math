/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSparseSplit

/-!
# CIR Lemma 5 with the stated time exponent and uniformity in the smooth target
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
variable {x y l r a b P K C L Z : ℝ} {n N k : ℕ}

open LSV.Interval (PriceDensity)
variable {a₀ : ℝ × ℝ → ℝ} {T m ε : ℝ}

/-- The same integer serves as the score moment and the spacing of the
selected scales. It lies below twice the requested time exponent. -/
theorem sparse_order (hP : 2 < P) (hm : P+1 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ 1 ≤ (k:ℝ) ∧ (k:ℝ)/2 ≤ m ∧ ((2*k+2:ℕ):ℝ)*P ≤ ((k*k:ℕ):ℝ) := by
  let k := ⌈2*P+1⌉₊
  have hh : 2*P+1 ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) < 2*P+1+1 := Nat.ceil_lt_add_one (by linarith)
  have hk : 0 < (k:ℝ) := by linarith
  refine ⟨k,by exact_mod_cast hk,by linarith,by linarith,?_⟩
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hh hk.le,hh]

/-- The two inequalities of (55) are integrated after dividing by the
displayed scale. The residual is smooth on the entire positive time slab.
The same constant works for every initial distribution and target with
the specified bounds. We allow m ≥ P+1 and ε = 0. -/
theorem sparse_uniform (H : V5.Elliptic a₀ T) (ht : 0 < T)
    (hP : 2 < P) (hε : 0 ≤ ε) (hm : P+1 ≤ m) :
    ∃ B ≥ (2:ℝ), ∀ {a : ℝ × ℝ → ℝ} (A : V5.Elliptic a T)
      {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν}, H.SameBounds A →
      V5.PriceEquation a T ν → Classical p a → ∀ l ∈ Ioc (0:ℝ) 1,
      ∃ b, Resolved (law (clock T m) p.q) (slab (Ioo 0 T)) P ε B l (Flow.target p.q) b ∧
        ∀ z ∈ slab (Ioo 0 T), ContDiffAt ℝ ∞ (Flow.target p.q - b) z := by
  obtain ⟨k,hk,h1,hu,hN⟩ := sparse_order hP hm
  obtain ⟨K,hK,hh⟩ := common_budget H ht h1 hu
  obtain ⟨J,hJ,hj⟩ := sparse_inputs hk.ne' hK
  obtain ⟨B,hB,h⟩ := sparse_split (by linarith : 0 ≤ P) hε hJ hk
  refine ⟨B,hB,?_⟩
  intro a A ν p he hν hp l hl
  obtain ⟨E,h₁,h₂⟩ := hh A he hν hp
  obtain ⟨D,G,W,hs⟩ := hj h₁ (clock_ae T m) h₂ hl
  have hr := h (Model.on_slab _ (clock_ae T m)) hl hk.ne' hN G W (hs k)
  exact ⟨_,hr,fun z hz => (G.smooth z hz).sub (hr.1 z hz).1⟩

theorem lemma_five (H : V5.Elliptic a₀ T) (ht : 0 < T)
    (hP : 2 < P) (hε : 0 < ε) (hm : P+2 < m) :
    ∃ B ≥ (2:ℝ), ∀ {a : ℝ × ℝ → ℝ} (A : V5.Elliptic a T)
      {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν}, H.SameBounds A →
      V5.PriceEquation a T ν → Classical p a → ∀ l ∈ Ioc (0:ℝ) 1,
      ∃ b, Resolved (law (clock T m) p.q) (slab (Ioo 0 T)) P ε B l (Flow.target p.q) b ∧
        ∀ z ∈ slab (Ioo 0 T), ContDiffAt ℝ ∞ (Flow.target p.q - b) z :=
  sparse_uniform H ht hP hε.le (by linarith)

end LogApprox
end
end LSV.Calibration.CIR
