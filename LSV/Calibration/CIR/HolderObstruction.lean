/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HolderDivergence

/-!
# One market for both obstructions of the English CIR paper
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}


/-- Proposition 6, with the obstruction to a measure-valued time
derivative on the same target as in Proposition 5. The price laws are
exact. These auxiliary joint densities are not asserted to solve the
joint evolution equation. -/
theorem proposition_six {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ico (0:ℝ) ((1-ν)/2)) :
    ∃ (a q : Field) (Q : ℝ → ProbabilityMeasure ℝ) (B : ℝ) (U : ℕ → Pt → ℝ → ℝ),
      Nonempty (Elliptic a 1) ∧ Morrey.SpatialHolder 1 a s ∧ PriceEquation a 1 Q ∧
      (∀ t ∈ Icc (0:ℝ) 1, SliceLaw (Q t) (fun x => q (t,x))) ∧
      (∀ x, q (0,x) = ProbabilityTheory.gaussianPDFReal 0 1 x) ∧
      ¬ OrderZero q ∧ ¬ MeasureDerivative q ∧
      (∀ n, Controlled ν B (U n)) ∧ (∀ n, ∀ t ∈ Icc (0:ℝ) 1, JointLaw q (U n) t) ∧
      ∀ m : ℝ, 0 ≤ m → Tendsto (fun n => priceTerm a q (U n) m) atTop atTop := by
  obtain ⟨F,hfit,hf⟩ := Frequency.rapid_exists hν.1 hs
  obtain ⟨a,ha⟩ := F.admissible ⟨hs.1,by linarith [hs.2,hν.1]⟩ hfit
  obtain ⟨Q,hQ,hq⟩ := F.equation ha
  obtain ⟨K,hk,hK⟩ := cut_bound
  have hu (n : ℕ) := F.controlled hν hk hK (Frequency.radius_fine n)
  refine ⟨_,_,Q,_,_,ha.elliptic,ha.holder,hQ,hq,fun x => ?_,F.no_order ha.positive,
    F.no_measure ha.positive,hu,fun n t ht =>
    (hu n).jointLaw (f := density F.mass a) (hq t ht),fun _ hm => F.holder_divergence ha hν hf hm⟩
  simp [density,(F.early (show (0:ℝ) ≤ 1/2 by norm_num) x).2.1,base,
    ProbabilityTheory.gaussianPDFReal]

end Wave
end
end LSV.Calibration.CIR
