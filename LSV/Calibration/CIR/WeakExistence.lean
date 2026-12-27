/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeakSolution

/-!
# Weak existence and exact calibration for the two CIR constructions
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


variable (D : Market) (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)}

theorem weak_weighted {b : ℝ} (hb : 1 + 1/min P.ν 1 < b)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun w => w.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .weighted ∧ F.b = b ∧ F.m = 2 ∧
        ∃ h : F.Limit, ∃ L, h.WeakSolution L := by
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  obtain ⟨F,hw,hb',hm⟩ := Sequence.weighted_exists D P φ hb hy hi
  obtain ⟨h⟩ := F.limit_exists hφ
  exact ⟨φ,hφ,F,hw,hb',hm,h,h.weak_solution hφ hx⟩

theorem weak_plain {K : ℝ≥0} (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {β : ℝ × ℝ → ℝ} (hβ : Score.TimeScore D.T ((D.target P).prices μ) β)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m ∧
        ∃ h : F.Limit, ∃ L, h.WeakSolution L := by
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  obtain ⟨F,hw,hm'⟩ := Sequence.plain_exists D P φ hr hy hi hβ hm
  obtain ⟨h⟩ := F.limit_exists hφ
  exact ⟨φ,hφ,F,hw,hm',h,h.weak_solution hφ hx⟩

end
end LSV.Calibration.CIR
