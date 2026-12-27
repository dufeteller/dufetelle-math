/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakExistence
import LSV.Calibration.CIR.StripEnergy

/-!
# Theorem 1 and the weak existence and regularity assertions of Theorem 2(i)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


variable (D : Market) (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)}

theorem weak_existence {b : ℝ} (hb : 1 + 1/min P.ν 1 < b)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun w => w.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .weighted ∧ F.b = b ∧ F.m = 2 ∧
        ∃ h : F.Limit, ∃ L, h.WeakSolution L ∧
          RootEnergy D P F.q.q h.p 2 .weighted F.K := by
  obtain ⟨φ,hφ,F,hw,hb',hm,h,L,hL⟩ := weak_weighted D P hb hx hy hi
  refine ⟨φ,hφ,F,hw,hb',hm,h,L,hL,?_⟩
  rw [← hw,← hm]
  exact h.root_energy

theorem weak_time_score {K : ℝ≥0} (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {β : ℝ × ℝ → ℝ} (hβ : Score.TimeScore D.T ((D.target P).prices μ) β)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m ∧
        ∃ h : F.Limit, ∃ L, h.WeakSolution L ∧
          RootEnergy D P F.q.q h.p m .plain F.K ∧ StripEnergy D P F.q.q h.p .plain := by
  obtain ⟨φ,hφ,F,hw,hm',h,L,hL⟩ := weak_plain D P hr hx hy hi hβ hm
  have he := h.root_energy
  rw [hm',hw] at he
  exact ⟨φ,hφ,F,hw,hm',h,L,hL,he,he.strip⟩

end
end LSV.Calibration.CIR
