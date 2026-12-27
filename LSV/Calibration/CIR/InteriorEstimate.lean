/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorChange

/-!
# A criterion for absolute continuity based on the energy of spatial averages
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open ProbabilityTheory
variable {n : ℕ} {p z : Cell} {C O : Set Point} {δ : ℝ}

variable {Q : Kernel ℝ Cell} [IsMarkovKernel Q] {w : Point → ℝ} {a : Cell → Cell}


structure Estimate (T R c K : ℝ) (f : Point → ℝ) where
  U : Point → ℝ
  W : Point → ℝ
  A : Point → ℝ
  V : Point → ℝ
  zero : ∀ z, U (0,z) = 0
  regular : ∀ z, AbsolutelyContinuousOnInterval (fun t => U (t,z)) 0 T
  rate : ∀ z, ∀ᵐ t ∂times T, W (t,z) = 2*deriv (fun s => U (s,z)) t
  integrable : Integrable f (slab T R)
  pairing : Integrable (fun z => U z*W z) (slab T R)
  cost : Integrable (fun z => A z*V z) (slab T R)
  comparison : ∀ᵐ z ∂slab T R, f z^2 ≤ A z*V z
  spatial : ∀ᵐ t ∂times T, (∫ z, U (t,z)*W (t,z) ∂region R) +
    c*(∫ z, A (t,z)*V (t,z) ∂region R) ≤ priceCost R c K

theorem estimate_ac (hT : 0 < T) (hc : 0 < c)
    (hw : Integrable w (law T Q)) (hp : ∀ᵐ b ∂law T Q, 0 ≤ w b)
    (ha : Measurable a) (hR : ∀ᵐ b ∂law T Q, w b ≠ 0 → inside R (a b.2))
    (E : ∀ n, Estimate T R c K (smear Q w a n)) :
    target T Q w a ≪ (volume : Measure Point) := by
  refine Measure.AbsolutelyContinuous.trans (target_ac (g := fun n z => (E n).A z*(E n).V z)
    (K := budget T R c K) hw hp ha hR (fun n => (E n).integrable)
    (fun n => (E n).cost) (fun n => (E n).comparison) ?_)
    (Measure.absolutelyContinuous_of_le (slab_le T R))
  exact fun n => dissipation hc hT (E n).zero (E n).pairing (E n).cost
    (E n).regular (E n).rate (E n).spatial

end InteriorDensity


end
end LSV.Calibration.CIR
