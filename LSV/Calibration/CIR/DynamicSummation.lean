/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicSeries

/-!
# Absorbing the logarithmic price term in the unweighted energy
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

namespace Tuning
variable (S : Tuning p w ξ)


theorem absorption (hk : 0 < K) (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ N ≥ (1:ℝ), ∀ A, S.Blocks K N A → |A| ≤ ε*N+C := by
  let L := K*S.mass
  have hl := mul_pos hk S.mass_pos
  let c := min 1 (ε/(2*L))
  have hl' : 0 < L := hl
  have hc : c ∈ Ioc (0:ℝ) 1 := ⟨by unfold c; positivity,min_le_left _ _⟩
  have hlc : L*c ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*L)).mp
      (show c ≤ ε/(2*L) from min_le_right _ _)
    linarith
  obtain ⟨C,hC,h⟩ := sublinear S.power_range.1 S.power_range.2
    (show 0 < L*(c^(-1-S.η)+1) by have := hc.1; positivity) (half_pos he)
  refine ⟨C,hC,fun N hn A ha => ?_⟩
  apply (S.series hk hn ha hc).trans
  change L*S.fee c N ≤ _
  rw [fee]
  linarith only [h N hn,mul_le_mul_of_nonneg_right hlc (zero_le_one.trans hn),hlc]

/-- The uniform conclusion in the last step of §10.4. The regular
pairing is tested separately so its resolution is independent of the
parameters of the dyadic decomposition. -/
theorem uniform (hk : 0 < K) (hl : 0 < L) {N A R : ℕ → ℝ} (hn : ∀ k, 1 ≤ N k)
    (hi : ∀ k, N k ≤ L + L*(R k - A k))
    (hr : ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ k, R k ≤ ε*N k+C)
    (hb : ∀ k, S.Blocks K (N k) (A k)) :
    ∃ M : ℝ, ∀ k, N k ≤ M := by
  let ε := 1/(4*L)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,h⟩ := S.absorption hk he
  obtain ⟨D,hD⟩ := hr ε he
  refine ⟨2*(L+L*(C+D)),fun k => ?_⟩
  have hh : R k-A k ≤ (ε*N k+D)+(ε*N k+C) :=
    sub_le_iff_le_add.mpr (by linarith [hD k,(abs_le.mp (h _ (hn k) _ (hb k))).1])
  have hu := mul_le_mul_of_nonneg_left hh hl.le
  have hf : L*(ε*N k) = N k/4 := by unfold ε; field_simp
  linarith only [hi k,hu,hf]

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
