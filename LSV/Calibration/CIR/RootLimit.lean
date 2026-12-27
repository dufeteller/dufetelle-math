/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProbeWeights

/-!
# Strong convergence of the two density roots paired against interior tests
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


variable (i : Axis)

theorem law_strong :
    Strong (D.model P).cylinder (fun n => i.law (L.pn n)) (i.law L.p) := by
  cases i
  · exact L.tilted_limit
  exact L.density

theorem law_positive :
    (∀ n, ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ i.law (L.pn n) z) ∧
    ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ i.law L.p z := by
  cases i
  · simp only [Axis.law,← Physical.calibrated_eq D P]
    exact ⟨L.calibrated.2.2.2.1,L.calibrated.2.2.1⟩
  exact ⟨L.positive,L.limit_nonnegative⟩

theorem root_pairing {f : Cylinder → ℝ} (hf : Interior D f) :
    let a := i.root P F.q.q
    (∀ n, Integrable (fun z => a (L.pn n) z*f z) (D.model P).cylinder) ∧
    Integrable (fun z => a L.p z*f z) (D.model P).cylinder ∧
    Tendsto (fun n => ∫ z, a (L.pn n) z*f z ∂(D.model P).cylinder) atTop
      (𝓝 (∫ z, a L.p z*f z ∂(D.model P).cylinder)) := by
  intro a
  let g (z) := f z / √(i.base P F.q.q z)
  have he (p : Cylinder → ℝ) :
      (fun z => √(i.law p z)*g z) =ᵐ[(D.model P).cylinder] fun z => a p z*f z := by
    filter_upwards [ae_interior D P] with z hz
    have hh : 0 < i.base P F.q.q z := F.base_pos i ⟨_,hz.1⟩ _ hz.2
    unfold a Axis.root
    rw [sqrt_div' _ hh.le]
    unfold g
    ring
  obtain ⟨hi,hj,hs⟩ := L.law_strong i
  obtain ⟨hp,hq⟩ := L.law_positive i
  have hg : MemLp g 2 (D.model P).cylinder := F.base_square i hf
  refine ⟨fun n => (square_product (square_root (hj n) (hp n)) hg).congr (he _),
    (square_product (square_root hi hq) hg).congr (he _),?_⟩
  rw [← integral_congr_ae (he L.p)]
  exact (sqrt_pairing hj hi hp hq hs hg).congr'
    (Eventually.of_forall fun _ => integral_congr_ae (he _))

end Limit

end Sequence

end
end LSV.Calibration.CIR
