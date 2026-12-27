/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedEnergy

/-!
# The starting inequality (10.1) for the actual limiting gradients
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open V5.Parabolic (Field)

open Physical

namespace Limit
variable {F} (L : F.Limit)

variable {K : ℝ≥0} {C δ : ℝ} {β : Field}


/-- The factor 2 between the individual bounds and their sum costs
only a change of the coercivity constant. The slack can be arbitrary. -/
theorem signed_energy (hw : F.U.mode = .plain) (hr : D.Spatial K) (hd : 0 < δ)
    (hc : 4*δ ≤ D.coercivity P) (hv : ∀ y > 0, F.B.drift y ≤ C)
    (hβ : Score.TimeScore D.T F.Z.Q β) {ε : ℝ} (he : 0 < ε) :
    ∃ E : L.Gradients, δ*(E.N-1) ≤ L.signedTotal K C δ β + ε := by
  obtain ⟨hb,G,hp,_,hs⟩ := L.signed_tail hw hr hd hc hv hβ he
  have hh := G.root_energy_of_spend hb hs
  rw [hp,hw] at hh
  choose v hwv hi hv' using hh
  let E : L.Gradients := ⟨v,hwv,hi⟩
  refine ⟨E,?_⟩
  obtain ⟨hx,he₁⟩ := E.row_integral .price
  obtain ⟨hy,he₂⟩ := E.row_integral .factor
  rw [Gradients.N,integral_add hx hy,he₁,he₂]
  have h₁ := (le_div_iff₀ (mul_pos two_pos hd)).mp (hv' .price)
  have h₂ := (le_div_iff₀ (mul_pos two_pos hd)).mp (hv' .factor)
  dsimp only [E]
  linarith only [h₁,h₂]

end Limit

end Sequence

end
end LSV.Calibration.CIR
