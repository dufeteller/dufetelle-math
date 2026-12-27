/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainSum
import LSV.Calibration.CIR.LinearFamily

/-!
# Strong calibration above the threshold 1/(2+ν) with a single initial factor moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}


namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {s : ℝ}

/-- The regularized laws obey (45) at every admissible power, with a
constant independent of the index of the smoothed price target. -/
theorem proposition_three (R : Gain.Choice P.ν s m)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (ha : Morrey.SpatialHolder D.T D.a s)
    (hf : ∀ n, F.a n = average D.a (Flux.radius n)) :
    ∀ ε > (0:ℝ), ∃ K : ℝ, ∀ n, |(F.U n).signed| ≤ ε*(F.U n).N+K := by
  have hm := R.large
  obtain ⟨C,_,hg⟩ := F.smooth_flux R.regular ha (by linarith) hf
  obtain ⟨B,_,hb⟩ := Construction.uniform_toll D P (N := m) (m := m)
    (by linarith) (by linarith)
  intro ε hε
  obtain ⟨K,hK⟩ := Construction.uniform_absorption R μ D.T B C hε
  refine ⟨K,fun n => ?_⟩
  obtain ⟨G⟩ := hg n
  exact ((F.U n).signed_sublinear G R hi (hb (F.target n) (F.same n) (F.U n))).trans
    (hK _ (F.U n).one_le)

end Family
end Regularization

namespace Extension
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {K : ℝ≥0} {s : ℝ}

/-- Theorem 2(ii) of the English CIR paper. No smoothness in time, no
strict Feller condition and no higher moment of the initial factor. -/
theorem theorem_two_ii.{u} (D : Market) (P : Parameters) (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hs : s ∈ Ioo (1/(2+P.ν)) 1) (ha : Morrey.SpatialHolder D.T D.a s) :
    StrongCalibration.{u} D P μ := by
  obtain ⟨m,⟨R⟩⟩ := Gain.choose P.positive hs
  have hm : 2 ≤ m := by exact_mod_cast R.large.le
  obtain ⟨S,B,_,J,hJ,F,hf,h⟩ := Regularization.select_linear P D hr hm hx hy hi
  refine F.strong hr hx hi R.horizon.le (by linarith [R.large]) (F.absorb hJ h ?_)
  intro ε hε
  obtain ⟨C,hC⟩ := F.proposition_three R hi ha hf ε hε
  exact ⟨C,fun n => (le_abs_self _).trans (hC n)⟩

end Extension
end
end LSV.Calibration.CIR
