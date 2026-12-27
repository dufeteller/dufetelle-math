/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootLimit

/-!
# Strong convergence in the two weighted L² spaces in Section 7.3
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

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)


theorem strong_roots (i : Axis) :
    let a := i.base P F.q.q
    let u := i.root P F.q.q
    Tendsto (fun n => ∫ z, a z*(u (L.pn n) z-u L.p z)^2 ∂(D.model P).cylinder)
      atTop (𝓝 0) := by
  intro a u
  obtain ⟨hi,hj,hl⟩ := L.law_strong i
  obtain ⟨hp,hq⟩ := L.law_positive i
  have he (n) : (fun z => a z*(u (L.pn n) z-u L.p z)^2) =ᵐ[(D.model P).cylinder]
      fun z => (√(i.law (L.pn n) z) - √(i.law L.p z))^2 := by
    filter_upwards [ae_interior D P] with z hz
    have hh : 0 < i.base P F.q.q z := F.base_pos i ⟨_,hz.1⟩ _ hz.2
    unfold a u Axis.root
    rw [sqrt_div' _ hh.le,sqrt_div' _ hh.le,← sub_div,div_pow,sq_sqrt hh.le,
      mul_div_cancel₀ _ hh.ne']
  simp_rw [integral_congr_ae (he _)]
  refine squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hl
  have hs := (square_root (hj n) (hp n)).sub (square_root hi hq)
  exact integral_mono_ae hs.integrable_sq ((hj n).sub hi).abs
    (((hp n).and hq).mono fun _ hz => root_distance hz.1 hz.2)

end Limit

end Sequence

end
end LSV.Calibration.CIR
