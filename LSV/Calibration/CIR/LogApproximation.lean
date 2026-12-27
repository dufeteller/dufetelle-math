/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogControl

/-!
# Lemma 7 from the high score moment and the price equation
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

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {G : ℝ × ℝ → ℝ}


def canonical (N : ℕ) (Q : ℝ × ℝ → ℝ) (l : ℝ) := blend l (Flow.levels N Q l)

theorem inputs (hn : N ≠ 0) (hk : 0 ≤ K) :
    ∃ B ≥ (0:ℝ), ∀ {I : Set ℝ} {Q G E : ℝ × ℝ → ℝ} {τ : Measure ℝ} [SFinite τ]
      {l : ℝ}, Flow I N Q G E → (∀ᵐ t ∂τ, t ∈ I) → Budget (plane τ) E K →
      l ∈ Ioc (0:ℝ) 1 → ∃ D,
      Levels (slab I) (Flow.target Q) (Flow.levels N Q l) D l ∧
      Moments (law τ Q) N B D := by
  obtain ⟨C,hC,hc⟩ := kernel_deriv N
  let A := max 16 (2*C)
  have ha : 16 ≤ A := le_max_left _ _
  have hb : 0 < A := by linarith
  refine ⟨A^N*(5*K),by positivity,?_⟩
  intro I Q G E τ _ l H hτ hi hl
  refine ⟨_,H.build hn hl ha ?_,H.moments hτ hn hi hk (by linarith) hl⟩
  intro r hr y
  exact (hc r hr y).trans (mul_le_mul_of_nonneg_right
    (by linarith [show 2*C ≤ A from le_max_right _ _]) (pow_nonneg (base_range _ _).1 _))

/-- The constants are simultaneous in the smooth price density, the
positive-time weight and the resolution. The case ε = 0 is included. -/
theorem lemma_seven {ε : ℝ} (hP : 2 < P) (hε : 0 ≤ ε) (hN : 4*P ≤ N) (hk : 0 ≤ K) :
    ∃ B ≥ (2:ℝ), ∀ {I : Set ℝ} {Q G E : ℝ × ℝ → ℝ} {τ : Measure ℝ} [SFinite τ],
      Flow I N Q G E → (∀ᵐ t ∂τ, t ∈ I) → Budget (plane τ) E K →
      ∀ l ∈ Ioc (0:ℝ) 1, Resolved (law τ Q) (slab I) P ε B l
        (Flow.target Q) (canonical N Q l) := by
  have hn : N ≠ 0 := by intro h; rw [h,Nat.cast_zero] at hN; linarith
  obtain ⟨A,hA,h⟩ := inputs hn hk
  obtain ⟨B,hB,hh⟩ := dyadic (show 0 ≤ P by linarith) hε hA
  refine ⟨B,hB,?_⟩
  intro I Q G E τ _ H hτ hi l hl
  obtain ⟨D,h₁,h₂⟩ := h H hτ hi hl
  exact hh (Model.on_slab Q hτ) hl hn hN h₁ h₂

theorem dynamic_split {p w ξ : ℝ} (T : Dynamic.Tuning p w ξ)
    (hN : 4*T.P ≤ N) (hk : 0 ≤ K) :
    ∃ B ≥ (2:ℝ), ∀ {I : Set ℝ} {Q G E : ℝ × ℝ → ℝ} {τ : Measure ℝ} [SFinite τ],
      Flow I N Q G E → (∀ᵐ t ∂τ, t ∈ I) → Budget (plane τ) E K →
      ∀ l ∈ Ioc (0:ℝ) 1,
        let b := canonical N Q l
        let e := Flow.target Q - b
        T.Split (law τ Q) B l (time b) (price e) e := by
  have hn : N ≠ 0 := by intro h; rw [h,Nat.cast_zero] at hN; linarith [T.large]
  obtain ⟨A,hA,h⟩ := inputs hn hk
  obtain ⟨B,hB,hh⟩ := split T hA
  refine ⟨B,hB,?_⟩
  intro I Q G E τ _ H hτ hi l hl
  obtain ⟨D,h₁,h₂⟩ := h H hτ hi hl
  exact hh (Model.on_slab Q hτ) hl hn hN h₁ h₂

end LogApprox
end
end LSV.Calibration.CIR
